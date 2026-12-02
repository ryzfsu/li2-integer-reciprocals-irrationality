/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 909 640 174547 122880 30938644801 5000000000 56314445426783397905472023335)
    (Row.mk 174547 122880 87283 61440 30938644801 5000000000 28159020424194165118738227302)
    (Row.mk 87283 61440 11639 8192 30938644801 5000000000 3754775750571941469099630268)
    (Row.mk 11639 8192 43651 30720 12375716067 2000000000 14081307914339489775011080240)
    (Row.mk 43651 30720 174623 122880 12375716067 2000000000 56328827044727026660640526220)
    (Row.mk 174623 122880 29107 20480 12375716067 2000000000 9388737070114751564329740745) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C00
end
