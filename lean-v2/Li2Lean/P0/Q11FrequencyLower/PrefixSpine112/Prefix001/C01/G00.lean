/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3187 5120 76507 122880 8923624439 2500000000 37534703867084347902520847779)
    (Row.mk 76507 122880 38263 61440 8923624439 2500000000 18769204716689027632229575254)
    (Row.mk 38263 61440 5103 8192 8923624439 2500000000 2502807664075175595555732974)
    (Row.mk 5103 8192 19141 30720 223260687 62500000 9386455112586124017987362794)
    (Row.mk 19141 30720 76583 122880 223260687 62500000 37549525901040049219716311853)
    (Row.mk 76583 122880 12767 20480 223260687 62500000 6258871885537616049178356072) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C01
end
