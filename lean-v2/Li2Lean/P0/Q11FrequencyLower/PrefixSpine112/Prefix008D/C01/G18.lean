/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 31653 20480 189937 122880 30187623839 5000000000 59223180472276236118836303828)
    (Row.mk 189937 122880 47489 30720 30187623839 5000000000 14806691829456188854449973851)
    (Row.mk 47489 30720 12665 8192 30187623839 5000000000 3948690276903973205001675671)
    (Row.mk 12665 8192 94997 61440 3773281581 625000000 29616970489741273427261498037)
    (Row.mk 94997 61440 190013 122880 3773281581 625000000 59237527795595384083643564367)
    (Row.mk 190013 122880 3959 2560 3773281581 625000000 1234189887539581076108566274) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C01
end
