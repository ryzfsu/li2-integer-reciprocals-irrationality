/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 643 640 24695 24576 10615305659 2000000000 9320024465633318195006248975)
    (Row.mk 24695 24576 61747 61440 10615305659 2000000000 23301879336497177629119010787)
    (Row.mk 61747 61440 41171 40960 10615305659 2000000000 15535798332559724372775904397)
    (Row.mk 41171 40960 30883 30720 53092413437 10000000000 11652757825556439716480255903)
    (Row.mk 30883 30720 123551 122880 53092413437 10000000000 46614667586638825314523794270)
    (Row.mk 123551 122880 4119 4096 53092413437 10000000000 1553943461697436126037708245) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C00
end
