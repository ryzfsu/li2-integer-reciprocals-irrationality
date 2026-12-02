/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7253 5120 174091 122880 61865710229 10000000000 56228151878329854486275537070)
    (Row.mk 174091 122880 17411 12288 61865710229 10000000000 5623174757453137112467261792)
    (Row.mk 17411 12288 58043 40960 61865710229 10000000000 18745114419755372702300474334)
    (Row.mk 58043 40960 43537 30720 6186727793 1000000000 14059734733134073711545762091)
    (Row.mk 43537 30720 174167 122880 6186727793 1000000000 56242534594344100186279103671)
    (Row.mk 174167 122880 29031 20480 6186727793 1000000000 9374355040781955400279702359) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C07
end
