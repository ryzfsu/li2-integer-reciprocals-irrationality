/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 13983 20480 83917 122880 19538911763 5000000000 38977058697126367900041753118)
    (Row.mk 83917 122880 2623 3840 19538911763 5000000000 1218148439177844136269048430)
    (Row.mk 2623 3840 5597 8192 19538911763 5000000000 2598962758388914901191681169)
    (Row.mk 5597 8192 41987 61440 9775680969 2500000000 19494066331782139190545665383)
    (Row.mk 41987 61440 83993 122880 9775680969 2500000000 38991823916892450166092643947)
    (Row.mk 83993 122880 7001 10240 9775680969 2500000000 3249626261319000691431477980) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C01
end
