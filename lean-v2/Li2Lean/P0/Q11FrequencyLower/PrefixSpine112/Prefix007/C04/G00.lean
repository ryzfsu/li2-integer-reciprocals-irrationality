/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1723 1280 165427 122880 95782587 15625000 54587283560503942656749879965)
    (Row.mk 165427 122880 82723 61440 95782587 15625000 27295442362067183485168154702)
    (Row.mk 82723 61440 11031 8192 95782587 15625000 3639632391682176377437363662)
    (Row.mk 11031 8192 41371 30720 3831648271 625000000 13649521753450314623968547836)
    (Row.mk 41371 30720 165503 122880 3831648271 625000000 54601688139842684575911868937)
    (Row.mk 165503 122880 27587 20480 3831648271 625000000 9100881542226567056952426779) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C04
end
