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
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

#include "utils/logger.h"

namespace pono {

namespace {

struct NameSubstitution
{
  std::string internal_name;
  std::string formula_name;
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

}  // namespace

SemanticIC3::SemanticIC3(const SafetyProperty & p,
                         const TransitionSystem & ts,
                         const smt::SmtSolver & solver,
                         PonoOptions opt,
                         Engine engine)
    : super(p, ts, solver, opt, engine), llm_event_counter_(0)
{
}

IC3Formula SemanticIC3::inductive_generalization(size_t i,
                                                  const IC3Formula & c)
{
  if (options_.semantic_ic3_blocking_mode_ == SEMANTIC_IC3_BLOCK_LLM) {
    write_llm_dry_run_event(i, c);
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

void SemanticIC3::write_llm_dry_run_event(size_t i, const IC3Formula & c)
{
  if (options_.semantic_ic3_event_log_.empty()) {
    return;
  }

  const std::string event_id =
      "semantic_ic3_event_" + std::to_string(llm_event_counter_++);
  std::ofstream out(options_.semantic_ic3_event_log_, std::ios::app);
  if (!out) {
    logger.log(1,
               "SemanticIC3 could not open event log {}",
               options_.semantic_ic3_event_log_);
    return;
  }

  out << render_llm_dry_run_event(event_id, i, c) << "\n";
  if (!out) {
    logger.log(1,
               "SemanticIC3 failed while writing event log {}",
               options_.semantic_ic3_event_log_);
  }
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
  out << "\"disposition\":\"fallback_after_dry_run\",";
  out << "\"input_file\":" << json_string(options_.filename_) << ",";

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
    out << "\"term\":"
        << json_string(term_string(get_frame_term(i - 1), substitutions))
        << ",";
  } else {
    out << "\"index\":null,";
    out << "\"term\":null,";
  }
  out << "\"clauses\":[";
  bool first_clause = true;
  if (i > 0) {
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
