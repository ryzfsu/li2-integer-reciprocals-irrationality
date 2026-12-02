/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 35567 20480 213421 122880 61082758717 10000000000 63649551897632283015394770074)
    (Row.mk 213421 122880 667 384 61082758717 10000000000 198916024528183849011533108)
    (Row.mk 667 384 71153 40960 61082758717 10000000000 21218901264166643533995608881)
    (Row.mk 71153 40960 106739 61440 12217349279 2000000000 31830139864038455985925913061)
    (Row.mk 106739 61440 213497 122880 12217349279 2000000000 63663855655751107692595882183)
    (Row.mk 213497 122880 17793 10240 12217349279 2000000000 5305619297960320780113145738) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C05
end
