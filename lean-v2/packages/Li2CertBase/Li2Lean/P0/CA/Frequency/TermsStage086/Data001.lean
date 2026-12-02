/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.TermsStage086.NumericCore

@[expose] public section

namespace Li2Lean.P0.CA.Frequency.TermsStage086

def state001 : List (ℚ × ℚ) := [
  ((mkRat (1) 1), (mkRat (5) 4)),
  ((mkRat (-1) 1), (mkRat (1) 4)),
  ((mkRat (1) 1), (mkRat (2) 1)),
  ((mkRat (-2) 1), (mkRat (0) 1)),
  ((mkRat (-3906249999) 3906250000), (mkRat (-1) 2)),
  ((mkRat (-1) 3906250000), (mkRat (-17) 32)),
  ((mkRat (0) 1), (mkRat (-9) 16)),
  ((mkRat (0) 1), (mkRat (-19) 32)),
  ((mkRat (0) 1), (mkRat (-5) 8)),
  ((mkRat (2) 1), (mkRat (-21) 32))
]

def input001 : List (ℚ × ℚ) := [
  ((mkRat (-2) 1), (mkRat (-21) 32)),
  ((mkRat (2) 1), (mkRat (-11) 16)),
  ((mkRat (-2) 1), (mkRat (-11) 16)),
  ((mkRat (2) 1), (mkRat (-23) 32)),
  ((mkRat (-2) 1), (mkRat (-23) 32)),
  ((mkRat (2) 1), (mkRat (-3) 4)),
  ((mkRat (-2) 1), (mkRat (-3) 4)),
  ((mkRat (2) 1), (mkRat (-25) 32)),
  ((mkRat (-211639859) 125000000), (mkRat (-25) 32)),
  ((mkRat (211639859) 125000000), (mkRat (-13) 16)),
  ((mkRat (-5792069021) 3906250000), (mkRat (-13) 16)),
  ((mkRat (5792069021) 3906250000), (mkRat (-27) 32)),
  ((mkRat (-665222737) 488281250), (mkRat (-27) 32)),
  ((mkRat (665222737) 488281250), (mkRat (-7) 8)),
  ((mkRat (-9890761169) 7812500000), (mkRat (-7) 8)),
  ((mkRat (9890761169) 7812500000), (mkRat (-29) 32))
]

end Li2Lean.P0.CA.Frequency.TermsStage086

end
