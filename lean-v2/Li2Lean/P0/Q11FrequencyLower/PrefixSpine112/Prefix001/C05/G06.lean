/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 13071 20480 15689 24576 36608812377 10000000000 7582495005650850469168339572)
    (Row.mk 15689 24576 613 960 36608812377 10000000000 296220130633180579644873202)
    (Row.mk 613 960 26161 40960 36608812377 10000000000 12639959458812159425397605070)
    (Row.mk 26161 40960 39251 61440 18317685671 5000000000 18961789997216648631981475240)
    (Row.mk 39251 61440 78521 122880 18317685671 5000000000 37927281575048519444584863491)
    (Row.mk 78521 122880 1309 2048 18317685671 5000000000 632183051971551478676567543) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C05
end
