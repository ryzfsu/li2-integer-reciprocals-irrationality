/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.TermsStage086.NumericCore

@[expose] public section

namespace Li2Lean.P0.CA.Frequency.TermsStage086

def state003 : List (ℚ × ℚ) := [
  ((mkRat (1) 1), (mkRat (5) 4)),
  ((mkRat (-1) 1), (mkRat (1) 4)),
  ((mkRat (1) 1), (mkRat (2) 1)),
  ((mkRat (-2) 1), (mkRat (0) 1)),
  ((mkRat (-3906249999) 3906250000), (mkRat (-1) 2)),
  ((mkRat (-1) 3906250000), (mkRat (-17) 32)),
  ((mkRat (0) 1), (mkRat (-9) 16)),
  ((mkRat (0) 1), (mkRat (-19) 32)),
  ((mkRat (0) 1), (mkRat (-5) 8)),
  ((mkRat (0) 1), (mkRat (-21) 32)),
  ((mkRat (0) 1), (mkRat (-11) 16)),
  ((mkRat (0) 1), (mkRat (-23) 32)),
  ((mkRat (0) 1), (mkRat (-3) 4)),
  ((mkRat (38360141) 125000000), (mkRat (-25) 32)),
  ((mkRat (3286706291) 15625000000), (mkRat (-13) 16)),
  ((mkRat (3762297) 31250000), (mkRat (-27) 32)),
  ((mkRat (752802623) 7812500000), (mkRat (-7) 8)),
  ((mkRat (1223131873) 15625000000), (mkRat (-29) 32)),
  ((mkRat (1037836169) 15625000000), (mkRat (-15) 16)),
  ((mkRat (899221991) 15625000000), (mkRat (-31) 32)),
  ((mkRat (792084751) 15625000000), (mkRat (-1) 1)),
  ((mkRat (707049449) 15625000000), (mkRat (-33) 32)),
  ((mkRat (79625447) 1953125000), (mkRat (-17) 16)),
  ((mkRat (578957103) 15625000000), (mkRat (-35) 32)),
  ((mkRat (529354129) 15625000000), (mkRat (-9) 8)),
  ((mkRat (13376883297) 15625000000), (mkRat (-37) 32))
]

def input003 : List (ℚ × ℚ) := [
  ((mkRat (-6444962947) 7812500000), (mkRat (-37) 32)),
  ((mkRat (6444962947) 7812500000), (mkRat (-19) 16)),
  ((mkRat (-12439646139) 15625000000), (mkRat (-19) 16)),
  ((mkRat (12439646139) 15625000000), (mkRat (-39) 32)),
  ((mkRat (-375672797) 488281250), (mkRat (-39) 32)),
  ((mkRat (375672797) 488281250), (mkRat (-5) 4)),
  ((mkRat (-290794937) 390625000), (mkRat (-5) 4)),
  ((mkRat (290794937) 390625000), (mkRat (-41) 32)),
  ((mkRat (-563367217) 781250000), (mkRat (-41) 32)),
  ((mkRat (563367217) 781250000), (mkRat (-21) 16)),
  ((mkRat (-10925183341) 15625000000), (mkRat (-21) 16)),
  ((mkRat (10925183341) 15625000000), (mkRat (-43) 32)),
  ((mkRat (-10603331153) 15625000000), (mkRat (-43) 32)),
  ((mkRat (10603331153) 15625000000), (mkRat (-11) 8)),
  ((mkRat (-10299833703) 15625000000), (mkRat (-11) 8)),
  ((mkRat (10299833703) 15625000000), (mkRat (-45) 32))
]

end Li2Lean.P0.CA.Frequency.TermsStage086

end
