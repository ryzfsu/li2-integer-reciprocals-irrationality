/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 31273 20480 187657 122880 15132857659 2500000000 58792687228823304859387384958)
    (Row.mk 187657 122880 46919 30720 15132857659 2500000000 14699068816271511520076775888)
    (Row.mk 46919 30720 12513 8192 15132857659 2500000000 3919990886087864563676091236)
    (Row.mk 12513 8192 93857 61440 60526199471 10000000000 29401725653760454071760487129)
    (Row.mk 93857 61440 187733 122880 60526199471 10000000000 58807039313696700851823828091)
    (Row.mk 187733 122880 7823 5120 60526199471 10000000000 2450442804576965909721514362) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C04
end
