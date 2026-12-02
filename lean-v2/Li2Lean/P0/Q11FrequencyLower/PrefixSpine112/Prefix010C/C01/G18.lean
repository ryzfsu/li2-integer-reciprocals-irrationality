/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 35909 20480 215473 122880 12245984573 2000000000 64035709240057586423024015002)
    (Row.mk 215473 122880 53873 30720 12245984573 2000000000 16009821086322943847428181631)
    (Row.mk 53873 30720 71837 40960 12245984573 2000000000 21347619814254221145373961921)
    (Row.mk 71837 40960 21553 12288 15308528157 2500000000 6404643453247155061389473117)
    (Row.mk 21553 12288 215549 122880 15308528157 2500000000 64050009614419736681591466984)
    (Row.mk 215549 122880 4491 2560 15308528157 2500000000 1334449681012677523016096435) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C01
end
