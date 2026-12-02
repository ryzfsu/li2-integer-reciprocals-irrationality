/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 2675 4096 80269 122880 18724817423 5000000000 38267668526901649950582611151)
    (Row.mk 80269 122880 2509 3840 18724817423 5000000000 1195980208696361374393907736)
    (Row.mk 2509 3840 26769 40960 18724817423 5000000000 12758354931097917095191994167)
    (Row.mk 26769 40960 40163 61440 7495122861 2000000000 19139381435971376746841086822)
    (Row.mk 40163 61440 16069 24576 7495122861 2000000000 7656492182848221611240803265)
    (Row.mk 16069 24576 6697 10240 7495122861 2000000000 3190513243349945687469404371) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C01
end
