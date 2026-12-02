/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7861 5120 188683 122880 60448774743 10000000000 58986426878310769627496583707)
    (Row.mk 188683 122880 94351 61440 60448774743 10000000000 29495007187762819827183690597)
    (Row.mk 94351 61440 62907 40960 60448774743 10000000000 19664533954269399446878349515)
    (Row.mk 62907 40960 9437 6144 60444833699 10000000000 2949859467008012878564517306)
    (Row.mk 9437 6144 188759 122880 60444833699 10000000000 59000776807583628785630479945)
    (Row.mk 188759 122880 31463 20480 60444833699 10000000000 9834060710846687162899606904) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C07
end
