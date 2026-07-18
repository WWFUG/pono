#include "core/fts.h"
#include "core/prop.h"
#include "engines/semantic_ic3.h"
#include "gtest/gtest.h"
#include "options/options.h"
#include "smt/available_solvers.h"
#include "tests/common_ts.h"
#include "utils/exceptions.h"
#include "utils/make_provers.h"
#include "utils/ts_analysis.h"

#include <cstdio>
#include <cstdint>
#include <fstream>
#include <sstream>
#include <unistd.h>

using namespace pono;
using namespace smt;
using namespace std;

namespace pono_tests {

class SemanticIC3UnitTests : public ::testing::Test,
                             public ::testing::WithParamInterface<SolverEnum>
{
 protected:
  void SetUp() override
  {
    s = create_solver_for(GetParam(), SEMANTIC_IC3, GetParam() == BTOR);
    boolsort = s->make_sort(BOOL);
    bvsort8 = s->make_sort(BV, 8);
  }

  SmtSolver s;
  Sort boolsort, bvsort8;
};

class TestableSemanticIC3 : public SemanticIC3
{
 public:
  using SemanticIC3::SemanticIC3;

  bool formula_is_valid(const IC3Formula & formula)
  {
    initialize();
    return ic3formula_check_valid(formula);
  }

  IC3Formula generalize_for_test(size_t level, const IC3Formula & cube)
  {
    initialize();
    return inductive_generalization(level, cube);
  }
};

TEST_P(SemanticIC3UnitTests, CounterSystemUnsafe)
{
  FunctionalTransitionSystem fts(s);
  Term max_val = fts.make_term(10, bvsort8);
  counter_system(fts, max_val);
  Term x = fts.named_terms().at("x");

  Term prop_term = s->make_term(BVUlt, x, max_val);
  SafetyProperty p(s, prop_term);

  SemanticIC3 semantic_ic3(p, fts, s);
  EXPECT_EQ(semantic_ic3.check_until(12), FALSE);
  vector<UnorderedTermMap> cex;
  EXPECT_TRUE(semantic_ic3.witness(cex));
}

TEST_P(SemanticIC3UnitTests, CounterSystemSafe)
{
  FunctionalTransitionSystem fts(s);
  Term max_val = fts.make_term(10, bvsort8);
  counter_system(fts, max_val);
  Term x = fts.named_terms().at("x");

  Term prop_term = s->make_term(BVUle, x, max_val);
  SafetyProperty p(s, prop_term);

  SemanticIC3 semantic_ic3(p, fts, s);
  EXPECT_EQ(semantic_ic3.prove(), TRUE);
  EXPECT_TRUE(check_invar(fts, prop_term, semantic_ic3.invar()));
}

TEST_P(SemanticIC3UnitTests, MakeProverSemanticIC3)
{
  FunctionalTransitionSystem fts(s);
  Term max_val = fts.make_term(4, bvsort8);
  counter_system(fts, max_val);
  Term x = fts.named_terms().at("x");

  Term prop_term = s->make_term(BVUlt, x, max_val);
  SafetyProperty p(s, prop_term);

  shared_ptr<SafetyProver> prover = make_prover(SEMANTIC_IC3, p, fts, s);
  EXPECT_EQ(prover->check_until(6), FALSE);
  vector<UnorderedTermMap> cex;
  EXPECT_TRUE(prover->witness(cex));
}

TEST_P(SemanticIC3UnitTests, AcceptsOnlyCurrentStateSemanticSingletons)
{
  FunctionalTransitionSystem fts(s);
  Term x = fts.make_statevar("x", bvsort8);
  Term y = fts.make_statevar("y", bvsort8);
  Term input = fts.make_inputvar("input", bvsort8);
  Term bool_input = fts.make_inputvar("bool_input", boolsort);
  fts.set_init(s->make_term(Equal, x, y));
  fts.assign_next(x, x);
  fts.assign_next(y, y);
  SafetyProperty p(s, s->make_term(true));
  TestableSemanticIC3 semantic_ic3(p, fts, s);

  Term relation = s->make_term(Equal, x, y);
  IC3Formula semantic_clause(relation, { relation }, true);
  EXPECT_TRUE(semantic_ic3.formula_is_valid(semantic_clause));

  Term input_relation = s->make_term(Equal, x, input);
  EXPECT_FALSE(semantic_ic3.formula_is_valid(
      IC3Formula(input_relation, { input_relation }, true)));
  EXPECT_FALSE(semantic_ic3.formula_is_valid(
      IC3Formula(bool_input, { bool_input }, true)));

  Term next_relation = s->make_term(Equal, fts.next(x), y);
  EXPECT_FALSE(semantic_ic3.formula_is_valid(
      IC3Formula(next_relation, { next_relation }, true)));

  EXPECT_FALSE(semantic_ic3.formula_is_valid(
      IC3Formula(relation, { relation }, false)));
  EXPECT_FALSE(semantic_ic3.formula_is_valid(
      IC3Formula(s->make_term(Not, relation), { relation }, true)));
}

TEST(SemanticIC3Options, DefaultsAndParsing)
{
  PonoOptions defaults;
  EXPECT_EQ(defaults.semantic_ic3_blocking_mode_,
            SEMANTIC_IC3_BLOCK_FALLBACK);
  EXPECT_EQ(defaults.semantic_ic3_advisor_timeout_ms_, 0);
  EXPECT_EQ(defaults.semantic_ic3_max_candidates_, 0);
  EXPECT_TRUE(defaults.semantic_ic3_event_log_.empty());
  EXPECT_TRUE(defaults.verilog_source_.empty());

  PonoOptions opts;
  vector<string> args({ "--engine",
                        "semantic-ic3",
                        "--semantic-ic3-blocking",
                        "llm",
                        "--semantic-ic3-advisor-timeout-ms",
                        "250",
                        "--semantic-ic3-max-candidates",
                        "3",
                        "--semantic-ic3-event-log",
                        "events.log",
                        "--verilog-source",
                        "design.sv" });
  EXPECT_EQ(opts.parse_and_set_options(args, false), pono::UNKNOWN);
  EXPECT_EQ(opts.engine_, SEMANTIC_IC3);
  EXPECT_EQ(opts.semantic_ic3_blocking_mode_, SEMANTIC_IC3_BLOCK_LLM);
  EXPECT_EQ(opts.semantic_ic3_advisor_timeout_ms_, 250);
  EXPECT_EQ(opts.semantic_ic3_max_candidates_, 3);
  EXPECT_EQ(opts.semantic_ic3_event_log_, "events.log");
  EXPECT_EQ(opts.verilog_source_, "design.sv");
  EXPECT_EQ(to_string(SEMANTIC_IC3), "semantic-ic3");
  EXPECT_TRUE(ic3_variants().count(SEMANTIC_IC3));
}

TEST(SemanticIC3Options, ParsesEveryBlockingMode)
{
  const vector<pair<string, SemanticIC3BlockingMode>> modes(
      { { "fallback", SEMANTIC_IC3_BLOCK_FALLBACK },
        { "llm", SEMANTIC_IC3_BLOCK_LLM } });

  for (const auto & mode : modes) {
    PonoOptions opts;
    vector<string> args({ "--semantic-ic3-blocking", mode.first });
    EXPECT_EQ(opts.parse_and_set_options(args, false), pono::UNKNOWN);
    EXPECT_EQ(opts.semantic_ic3_blocking_mode_, mode.second);
  }
}

TEST(SemanticIC3Options, RejectsInvalidValues)
{
  PonoOptions invalid_mode;
  vector<string> bad_mode({ "--semantic-ic3-blocking", "not-a-mode" });
  EXPECT_EQ(invalid_mode.parse_and_set_options(bad_mode, false), ERROR);

  PonoOptions invalid_number;
  vector<string> bad_number(
      { "--semantic-ic3-max-candidates", "not-a-number" });
  EXPECT_EQ(invalid_number.parse_and_set_options(bad_number, false), ERROR);

  PonoOptions negative_number;
  vector<string> negative({ "--semantic-ic3-advisor-timeout-ms", "-1" });
  EXPECT_EQ(negative_number.parse_and_set_options(negative, false), ERROR);
}

TEST(SemanticIC3Options, RejectsRemovedModesAndReplayOption)
{
  for (const string & mode : { "fixture", "replay", "process" }) {
    PonoOptions opts;
    vector<string> args({ "--semantic-ic3-blocking", mode });
    EXPECT_EQ(opts.parse_and_set_options(args, false), ERROR);
  }

  PonoOptions replay_option;
  vector<string> args({ "--semantic-ic3-replay-log", "responses.log" });
  EXPECT_EQ(replay_option.parse_and_set_options(args, false), ERROR);
}

TEST_P(SemanticIC3UnitTests, LlmModeWritesDryRunEventAndFallsBack)
{
  FunctionalTransitionSystem fts(s);
  Term x = fts.make_statevar("x", bvsort8);
  fts.set_init(s->make_term(Equal, x, s->make_term(0, bvsort8)));
  fts.assign_next(x, x);
  Term prop_term = s->make_term(true);
  SafetyProperty p(s, prop_term);

  const string base = string("/tmp/semantic_ic3_") + to_string(getpid()) + "_"
                      + to_string(reinterpret_cast<uintptr_t>(this));
  const string log_path = base + ".jsonl";
  const string verilog_path = base + ".sv";
  remove(log_path.c_str());
  remove(verilog_path.c_str());

  {
    ofstream verilog(verilog_path);
    ASSERT_TRUE(verilog);
    verilog << "module top; endmodule\n";
  }

  PonoOptions opts;
  opts.semantic_ic3_blocking_mode_ = SEMANTIC_IC3_BLOCK_LLM;
  opts.semantic_ic3_event_log_ = log_path;
  opts.verilog_source_ = verilog_path;
  opts.btor2_symbol_map_["x"] = "rtl.x";

  TestableSemanticIC3 semantic_ic3(p, fts, s, opts);
  Term target = s->make_term(Equal, x, s->make_term(1, bvsort8));
  IC3Formula cube(target, { target }, false);
  IC3Formula generalized = semantic_ic3.generalize_for_test(1, cube);
  EXPECT_TRUE(generalized.disjunction);

  ifstream log(log_path);
  ASSERT_TRUE(log);
  stringstream buf;
  buf << log.rdbuf();
  const string contents = buf.str();
  EXPECT_NE(contents.find("\"kind\":\"semantic_ic3_llm_dry_run\""),
            string::npos);
  EXPECT_NE(contents.find("\"disposition\":\"fallback_after_dry_run\""),
            string::npos);
  EXPECT_NE(contents.find("\"formula_name\":\"rtl.x\""), string::npos);
  EXPECT_NE(contents.find("\"internal_pono_name\":\"x\""), string::npos);
  EXPECT_NE(contents.find("|rtl.x|"), string::npos);
  EXPECT_NE(contents.find("\"property\":\"true\""), string::npos);
  EXPECT_EQ(contents.find("\"bad_state\""), string::npos);
  EXPECT_EQ(contents.find("\"assertion\""), string::npos);
  EXPECT_EQ(contents.find("\"implicit_property\""), string::npos);
  EXPECT_NE(contents.find("\"verilog_source_status\":\"included\""),
            string::npos);
  EXPECT_NE(contents.find("module top; endmodule"), string::npos);

  remove(log_path.c_str());
  remove(verilog_path.c_str());
}

INSTANTIATE_TEST_SUITE_P(ParameterizedSolverSemanticIC3UnitTests,
                         SemanticIC3UnitTests,
                         testing::ValuesIn(available_solver_enums()));

}  // namespace pono_tests
