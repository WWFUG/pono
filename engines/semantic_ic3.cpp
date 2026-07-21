/*********************                                                  */
/*! \file semantic_ic3.cpp
** \verbatim
** This file is part of the pono project.
** Copyright (c) 2026 by the authors listed in the file AUTHORS
** in the top-level source directory) and their institutional affiliations.
** All rights reserved.  See the file LICENSE in the top-level source
** directory for licensing information.\endverbatim
**
** \brief IC3Bits variant with extension points for solver-validated semantic
**        blocking lemmas
**/

#include "engines/semantic_ic3.h"

#include <algorithm>
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

#include <unistd.h>

#include "smt-switch/smtlib_reader.h"
#include "utils/logger.h"

namespace pono {

namespace {

struct NameSubstitution
{
  std::string internal_name;
  std::string formula_name;
};

class CaptureAssertionReader : public smt::SmtLibReader
{
 public:
  CaptureAssertionReader(smt::SmtSolver & solver,
                         const std::unordered_map<std::string, smt::Term> & symbols)
      : smt::SmtLibReader(solver), symbols_(symbols)
  {
  }

  void new_symbol(const std::string & name, const smt::Sort & sort) override
  {
    const auto it = symbols_.find(name);
    if (it == symbols_.end()) {
      smt::SmtLibReader::new_symbol(name, sort);
      return;
    }

    if (it->second->get_sort() != sort) {
      throw SmtException("sort mismatch for SemanticIC3 LLM symbol " + name);
    }
    global_symbols_.add_mapping(name, it->second);
    all_symbols_[name] = it->second;
  }

  void assert_formula(const smt::Term & assertion) override
  {
    if (assertion_) {
      throw SmtException("SemanticIC3 LLM candidate had multiple asserts");
    }
    assertion_ = assertion;
  }

  const smt::Term & assertion() const { return assertion_; }

 private:
  const std::unordered_map<std::string, smt::Term> & symbols_;
  smt::Term assertion_;
};

std::string json_escape(const std::string & in)
{
  std::ostringstream out;
  for (const char ch : in) {
    const unsigned char uch = static_cast<unsigned char>(ch);
    switch (ch) {
      case '"': out << "\\\""; break;
      case '\\': out << "\\\\"; break;
      case '\b': out << "\\b"; break;
      case '\f': out << "\\f"; break;
      case '\n': out << "\\n"; break;
      case '\r': out << "\\r"; break;
      case '\t': out << "\\t"; break;
      default:
        if (uch < 0x20) {
          out << "\\u00";
          const char * hex = "0123456789abcdef";
          out << hex[(uch >> 4) & 0xf] << hex[uch & 0xf];
        } else {
          out << ch;
        }
    }
  }
  return out.str();
}

std::string json_string(const std::string & in)
{
  return "\"" + json_escape(in) + "\"";
}

std::string json_unescape(const std::string & in)
{
  std::ostringstream out;
  for (std::size_t idx = 0; idx < in.size(); ++idx) {
    if (in[idx] != '\\' || idx + 1 >= in.size()) {
      out << in[idx];
      continue;
    }
    const char ch = in[++idx];
    switch (ch) {
      case '"': out << '"'; break;
      case '\\': out << '\\'; break;
      case '/': out << '/'; break;
      case 'b': out << '\b'; break;
      case 'f': out << '\f'; break;
      case 'n': out << '\n'; break;
      case 'r': out << '\r'; break;
      case 't': out << '\t'; break;
      default:
        // The current oracle output should not need unicode escapes for
        // formula_smtlib2. Preserve unknown escapes rather than guessing.
        out << '\\' << ch;
        break;
    }
  }
  return out.str();
}

bool extract_json_string_field(const std::string & json,
                               const std::string & key,
                               std::string & value)
{
  const std::string needle = "\"" + key + "\"";
  std::size_t pos = json.find(needle);
  if (pos == std::string::npos) {
    return false;
  }
  pos = json.find(':', pos + needle.size());
  if (pos == std::string::npos) {
    return false;
  }
  ++pos;
  while (pos < json.size() && std::isspace(static_cast<unsigned char>(json[pos]))) {
    ++pos;
  }
  if (pos >= json.size() || json[pos] != '"') {
    return false;
  }
  ++pos;

  std::ostringstream raw;
  bool escaped = false;
  for (; pos < json.size(); ++pos) {
    const char ch = json[pos];
    if (escaped) {
      raw << '\\' << ch;
      escaped = false;
    } else if (ch == '\\') {
      escaped = true;
    } else if (ch == '"') {
      value = json_unescape(raw.str());
      return true;
    } else {
      raw << ch;
    }
  }
  return false;
}

bool write_file(const std::string & path, const std::string & contents)
{
  std::ofstream out(path);
  if (!out) {
    return false;
  }
  out << contents;
  return static_cast<bool>(out);
}

bool file_exists(const std::string & path)
{
  std::ifstream in(path);
  return static_cast<bool>(in);
}

std::string shell_quote(const std::string & in)
{
  std::ostringstream out;
  out << "'";
  for (const char ch : in) {
    if (ch == '\'') {
      out << "'\\''";
    } else {
      out << ch;
    }
  }
  out << "'";
  return out.str();
}

std::string temp_prefix(const std::string & event_log,
                        const std::string & event_id,
                        std::size_t counter)
{
  if (!event_log.empty()) {
    return event_log + "." + event_id;
  }
  std::ostringstream out;
  out << "/tmp/semantic_ic3_" << getpid() << "_" << counter;
  return out.str();
}

std::string default_python()
{
  return file_exists(".venv/bin/python") ? ".venv/bin/python" : "python3";
}

std::string term_string(const smt::Term & term)
{
  return term ? term->to_string() : "";
}

bool is_symbol_char(char ch)
{
  const unsigned char uch = static_cast<unsigned char>(ch);
  return std::isalnum(uch) || ch == '_' || ch == '.' || ch == '$';
}

std::string quoted_formula_symbol(const std::string & symbol)
{
  return "|" + symbol + "|";
}

std::string render_with_formula_names(const std::string & raw,
                                      const std::vector<NameSubstitution> & subs)
{
  std::ostringstream out;
  for (std::size_t idx = 0; idx < raw.size();) {
    bool replaced = false;
    for (const auto & sub : subs) {
      if (sub.internal_name.empty()
          || raw.compare(idx, sub.internal_name.size(), sub.internal_name)) {
        continue;
      }

      const bool left_boundary =
          idx == 0 || !is_symbol_char(raw[idx - 1]);
      const std::size_t end = idx + sub.internal_name.size();
      const bool right_boundary =
          end == raw.size() || !is_symbol_char(raw[end]);
      if (left_boundary && right_boundary) {
        out << quoted_formula_symbol(sub.formula_name);
        idx = end;
        replaced = true;
        break;
      }
    }

    if (!replaced) {
      out << raw[idx++];
    }
  }

  return out.str();
}

std::string term_string(const smt::Term & term,
                        const std::vector<NameSubstitution> & subs)
{
  return render_with_formula_names(term_string(term), subs);
}

std::string sort_name(const smt::Sort & sort)
{
  switch (sort->get_sort_kind()) {
    case smt::BOOL: return "bool";
    case smt::BV: return "bv";
    default: return sort->to_string();
  }
}

std::size_t sort_width(const smt::Sort & sort)
{
  switch (sort->get_sort_kind()) {
    case smt::BOOL: return 1;
    case smt::BV: return sort->get_width();
    default: return 0;
  }
}

bool read_file(const std::string & path,
               std::string & contents,
               std::string & error)
{
  if (path.empty()) {
    error = "not_provided";
    return false;
  }

  std::ifstream in(path);
  if (!in) {
    error = "open_failed";
    return false;
  }

  std::ostringstream buf;
  buf << in.rdbuf();
  contents = buf.str();
  return true;
}

bool read_file_contents(const std::string & path, std::string & contents)
{
  std::ifstream in(path);
  if (!in) {
    return false;
  }
  std::ostringstream buf;
  buf << in.rdbuf();
  contents = buf.str();
  return true;
}

std::string sort_declaration(const smt::Sort & sort)
{
  switch (sort->get_sort_kind()) {
    case smt::BOOL: return "Bool";
    case smt::BV:
      return "(_ BitVec " + std::to_string(sort->get_width()) + ")";
    default: return sort->to_string();
  }
}

}  // namespace

SemanticIC3::SemanticIC3(const SafetyProperty & p,
                         const TransitionSystem & ts,
                         const smt::SmtSolver & solver,
                         PonoOptions opt,
                         Engine engine)
    : super(p, ts, solver, opt, engine),
      llm_event_counter_(0),
      llm_call_counter_(0)
{
}

IC3Formula SemanticIC3::inductive_generalization(size_t i,
                                                  const IC3Formula & c)
{
  if (options_.semantic_ic3_blocking_mode_ == SEMANTIC_IC3_BLOCK_LLM) {
    const std::size_t event_counter = llm_event_counter_++;
    const std::string event_id =
        "semantic_ic3_event_" + std::to_string(event_counter);
    const std::string event_json = render_llm_dry_run_event(event_id, i, c);

    if (!options_.semantic_ic3_event_log_.empty()) {
      std::ofstream out(options_.semantic_ic3_event_log_, std::ios::app);
      if (out) {
        out << event_json << "\n";
      } else {
        logger.log(1,
                   "SemanticIC3 could not open event log {}",
                   options_.semantic_ic3_event_log_);
      }
    }

    IC3Formula llm_out;
    if (try_llm_generalization(event_id, event_json, i, c, llm_out)) {
      return llm_out;
    }
  }

  return super::inductive_generalization(i, c);
}

bool SemanticIC3::ic3formula_check_valid(const IC3Formula & u) const
{
  if (super::ic3formula_check_valid(u) && ts_.only_curr(u.term)) {
    return true;
  }

  // Semantic clauses are deliberately opaque singleton disjunctions. This
  // keeps the inherited IC3 core from treating subterms as independently
  // removable literals.
  return u.disjunction && u.children.size() == 1
         && u.term == u.children.front()
         && u.children.front()->get_sort() == boolsort_
         && ts_.only_curr(u.children.front());
}

bool SemanticIC3::try_llm_generalization(const std::string & event_id,
                                         const std::string & event_json,
                                         size_t i,
                                         const IC3Formula & c,
                                         IC3Formula & out)
{
  if (options_.semantic_ic3_oracle_.empty()) {
    return false;
  }
  if (llm_call_counter_ >= options_.semantic_ic3_max_llm_calls_) {
    logger.log(2,
               "SemanticIC3 reached LLM oracle call limit {}; falling back",
               options_.semantic_ic3_max_llm_calls_);
    return false;
  }

  const std::string base =
      temp_prefix(options_.semantic_ic3_event_log_, event_id, llm_event_counter_);
  const std::string event_path = base + ".event.json";
  const std::string candidate_path = base + ".candidate.json";
  const std::string artifact_dir = base + ".artifacts";

  if (!write_file(event_path, event_json + "\n")) {
    logger.log(1, "SemanticIC3 could not write LLM event {}", event_path);
    return false;
  }

  std::string cmd =
      shell_quote(default_python()) + " "
      + shell_quote(options_.semantic_ic3_oracle_) + " --event-json "
      + shell_quote(event_path) + " --out " + shell_quote(candidate_path)
      + " --artifact-dir " + shell_quote(artifact_dir);
  if (!options_.semantic_ic3_llm_config_.empty()) {
    cmd += " --config " + shell_quote(options_.semantic_ic3_llm_config_);
  }

  ++llm_call_counter_;
  const int rc = std::system(cmd.c_str());
  if (rc != 0) {
    logger.log(2,
               "SemanticIC3 LLM oracle failed for {} with status {}; falling "
               "back for this obligation",
               event_id,
               rc);
    return false;
  }

  std::string candidate_json;
  if (!read_file_contents(candidate_path, candidate_json)) {
    logger.log(1,
               "SemanticIC3 could not read LLM candidate {}",
               candidate_path);
    return false;
  }

  std::string status;
  if (!extract_json_string_field(candidate_json, "status", status)
      || status != "ok") {
    logger.log(2, "SemanticIC3 LLM candidate for {} was not ok", event_id);
    return false;
  }

  std::string formula_smtlib2;
  if (!extract_json_string_field(
          candidate_json, "formula_smtlib2", formula_smtlib2)) {
    logger.log(1,
               "SemanticIC3 LLM candidate for {} had no formula_smtlib2",
               event_id);
    return false;
  }

  smt::Term lemma;
  try {
    lemma = parse_llm_candidate_formula(formula_smtlib2);
  }
  catch (const std::exception & e) {
    logger.log(2,
               "SemanticIC3 failed to parse LLM candidate for {}: {}",
               event_id,
               e.what());
    return false;
  }

  if (!lemma || lemma->get_sort() != boolsort_ || !ts_.only_curr(lemma)) {
    logger.log(2,
               "SemanticIC3 rejected LLM candidate for {}: not a current-state "
               "Boolean formula",
               event_id);
    return false;
  }

  const smt::Term blocked_cube = smart_not(lemma);
  if (check_intersects(c.term, lemma)) {
    logger.log(2,
               "SemanticIC3 rejected LLM candidate for {}: it does not block "
               "the target cube",
               event_id);
    return false;
  }
  if (check_intersects_initial(blocked_cube)) {
    logger.log(2,
               "SemanticIC3 rejected LLM candidate for {}: it excludes an "
               "initial state",
               event_id);
    return false;
  }

  IC3Formula blocked = ic3formula_conjunction({ blocked_cube });
  IC3Formula rel_out;
  if (!rel_ind_check(i, blocked, rel_out, false)) {
    logger.log(2,
               "SemanticIC3 rejected LLM candidate for {}: relative induction "
               "failed",
               event_id);
    return false;
  }

  out = IC3Formula(lemma, { lemma }, true);
  logger.log(2,
             "SemanticIC3 accepted LLM candidate for {}: {}",
             event_id,
             lemma);
  return true;
}

smt::Term SemanticIC3::parse_llm_candidate_formula(const std::string & formula)
{
  std::unordered_map<std::string, smt::Term> symbols;
  for (const auto & sv : ts_.statevars()) {
    symbols[llm_formula_name(sv)] = sv;
  }

  std::ostringstream script;
  script << "(set-logic ALL)\n";
  for (const auto & sv : ts_.statevars()) {
    script << "(declare-fun " << quoted_formula_symbol(llm_formula_name(sv))
           << " () " << sort_declaration(sv->get_sort()) << ")\n";
  }
  script << "(assert " << formula << ")\n";

  const std::string path =
      temp_prefix("", "candidate_parse", llm_event_counter_) + ".smt2";
  if (!write_file(path, script.str())) {
    throw SmtException("could not write temporary candidate SMT-LIB file");
  }

  CaptureAssertionReader reader(solver_, symbols);
  const int parse_res = reader.parse(path);
  std::remove(path.c_str());
  if (parse_res != 0) {
    throw SmtException("SMT-LIB parser returned nonzero status");
  }
  if (!reader.assertion()) {
    throw SmtException("candidate SMT-LIB script had no assertion");
  }
  return reader.assertion();
}

std::string SemanticIC3::render_llm_dry_run_event(
    const std::string & event_id, size_t i, const IC3Formula & c) const
{
  std::ostringstream out;

  std::string verilog_source;
  std::string verilog_status;
  const bool have_verilog = read_file(options_.verilog_source_,
                                      verilog_source,
                                      verilog_status);

  std::vector<smt::Term> statevars(ts_.statevars().begin(),
                                   ts_.statevars().end());
  std::sort(statevars.begin(),
            statevars.end(),
            [this](const smt::Term & lhs, const smt::Term & rhs) {
              const std::string lname = llm_formula_name(lhs);
              const std::string rname = llm_formula_name(rhs);
              return lname == rname ? term_string(lhs) < term_string(rhs)
                                    : lname < rname;
            });

  std::vector<NameSubstitution> substitutions;
  substitutions.reserve(statevars.size());
  bool have_btor2_symbols = false;
  for (const auto & sv : statevars) {
    const std::string internal_name = ts_.get_name(sv);
    const std::string formula_name = llm_formula_name(sv);
    have_btor2_symbols = have_btor2_symbols || formula_name != internal_name;
    substitutions.push_back({ internal_name, formula_name });
  }
  std::sort(substitutions.begin(),
            substitutions.end(),
            [](const NameSubstitution & lhs, const NameSubstitution & rhs) {
              return lhs.internal_name.size() > rhs.internal_name.size();
            });

  out << "{";
  out << "\"kind\":\"semantic_ic3_llm_dry_run\",";
  out << "\"event_id\":" << json_string(event_id) << ",";
  out << "\"level\":" << i << ",";
  out << "\"mode\":\"llm\",";
  out << "\"disposition\":"
      << json_string(options_.semantic_ic3_oracle_.empty()
                         ? "fallback_after_dry_run"
                         : "oracle_attempt")
      << ",";
  out << "\"input_file\":" << json_string(options_.filename_) << ",";

  out << "\"oracle_config\":{";
  if (options_.semantic_ic3_llm_config_.empty()) {
    out << "\"path\":null,\"selection\":\"oracle_default\"";
  } else {
    out << "\"path\":" << json_string(options_.semantic_ic3_llm_config_)
        << ",\"selection\":\"explicit\"";
  }
  out << "},";

  out << "\"source\":{";
  if (options_.verilog_source_.empty()) {
    out << "\"verilog_source_path\":null,";
  } else {
    out << "\"verilog_source_path\":"
        << json_string(options_.verilog_source_) << ",";
  }
  out << "\"verilog_source_status\":"
      << json_string(have_verilog ? "included" : verilog_status) << ",";
  if (have_verilog) {
    out << "\"verilog_source\":" << json_string(verilog_source);
  } else {
    out << "\"verilog_source\":null";
  }
  out << "},";

  out << "\"state_map\":{";
  out << "\"source\":"
      << json_string(have_btor2_symbols ? "btor2_symbol_map"
                                        : "transition_system_statevars")
      << ",";
  out << "\"registers\":[";
  for (std::size_t idx = 0; idx < statevars.size(); ++idx) {
    if (idx) {
      out << ",";
    }
    const smt::Term & sv = statevars[idx];
    const smt::Sort sort = sv->get_sort();
    const std::string internal_name = ts_.get_name(sv);
    const std::string formula_name = llm_formula_name(sv);
    out << "{";
    out << "\"formula_name\":" << json_string(formula_name) << ",";
    out << "\"internal_pono_name\":" << json_string(internal_name) << ",";
    out << "\"sort\":" << json_string(sort_name(sort)) << ",";
    out << "\"width\":" << sort_width(sort) << ",";
    out << "\"term\":" << json_string(term_string(sv, substitutions));
    out << "}";
  }
  out << "]},";

  out << "\"constraints\":[";
  const auto & constraints = ts_.constraints();
  for (std::size_t idx = 0; idx < constraints.size(); ++idx) {
    if (idx) {
      out << ",";
    }
    out << json_string(term_string(constraints[idx].first, substitutions));
  }
  out << "],";

  out << "\"property\":";
  out << json_string(term_string(smart_not(bad_), substitutions));
  out << ",";

  out << "\"target_cube\":{";
  out << "\"term\":" << json_string(term_string(c.term, substitutions)) << ",";
  out << "\"disjunction\":" << (c.disjunction ? "true" : "false") << ",";
  out << "\"children\":[";
  for (std::size_t idx = 0; idx < c.children.size(); ++idx) {
    if (idx) {
      out << ",";
    }
    out << json_string(term_string(c.children[idx], substitutions));
  }
  out << "]},";

  out << "\"logical_frame\":{";
  if (i > 0) {
    out << "\"index\":" << (i - 1) << ",";
  } else {
    out << "\"index\":null,";
  }
  out << "\"clauses\":[";
  bool first_clause = true;
  if (i == 1) {
    out << "{";
    out << "\"stored_at_frame\":0,";
    out << "\"term\":"
        << json_string(term_string(ts_.init(), substitutions));
    out << "}";
  } else if (i > 1) {
    for (std::size_t frame_idx = i - 1; frame_idx < frames_.size();
         ++frame_idx) {
      for (const auto & frame_clause : frames_[frame_idx]) {
        if (!first_clause) {
          out << ",";
        }
        first_clause = false;
        out << "{";
        out << "\"stored_at_frame\":" << frame_idx << ",";
        out << "\"term\":"
            << json_string(term_string(frame_clause.term, substitutions));
        out << "}";
      }
    }
  }
  out << "]";
  out << "}";

  out << "}";
  return out.str();
}

std::string SemanticIC3::llm_formula_name(const smt::Term & statevar) const
{
  const std::string internal_name = ts_.get_name(statevar);
  const auto it = options_.btor2_symbol_map_.find(internal_name);
  if (it != options_.btor2_symbol_map_.end() && !it->second.empty()) {
    return it->second;
  }
  return internal_name;
}

}  // namespace pono
