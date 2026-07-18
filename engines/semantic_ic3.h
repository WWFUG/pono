/*********************                                                  */
/*! \file semantic_ic3.h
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

#pragma once

#include <cstddef>
#include <string>

#include "engines/ic3bits.h"

namespace pono {

class SemanticIC3 : public IC3Bits
{
 public:
  SemanticIC3(const SafetyProperty & p,
              const TransitionSystem & ts,
              const smt::SmtSolver & solver,
              PonoOptions opt = {},
              Engine engine = Engine::SEMANTIC_IC3);

  typedef IC3Bits super;

 protected:
  IC3Formula inductive_generalization(size_t i,
                                      const IC3Formula & c) override;

  bool ic3formula_check_valid(const IC3Formula & u) const override;

 private:
  std::size_t llm_event_counter_;

  void write_llm_dry_run_event(size_t i, const IC3Formula & c);

  std::string render_llm_dry_run_event(const std::string & event_id,
                                       size_t i,
                                       const IC3Formula & c) const;

  std::string llm_formula_name(const smt::Term & statevar) const;
};

}  // namespace pono
