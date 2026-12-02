/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 7197 4096 215929 122880 1914487123 312500000 64121509625635261391503305335)
    (Row.mk 215929 122880 53987 30720 1914487123 312500000 16031271136227112552395007305)
    (Row.mk 53987 30720 71989 40960 1914487123 312500000 21376219818816486208108325868)
    (Row.mk 71989 40960 107993 61440 30633909743 5000000000 32066117180129789838169750095)
    (Row.mk 107993 61440 43201 24576 30633909743 5000000000 12827161851268021223026957449)
    (Row.mk 43201 24576 9001 5120 30633909743 5000000000 2672474339362180433300606223) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C02
end
