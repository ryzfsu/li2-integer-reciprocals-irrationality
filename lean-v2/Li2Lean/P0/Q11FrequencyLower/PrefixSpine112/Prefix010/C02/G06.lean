/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 34731 20480 41681 24576 1215152463 200000000 12541044000699284097852461261)
    (Row.mk 41681 24576 26053 15360 1215152463 200000000 7838599761184730027328357237)
    (Row.mk 26053 15360 69481 40960 1215152463 200000000 20904125389063753749712738296)
    (Row.mk 69481 40960 104231 61440 15190250357 2500000000 31357977118319049350593334612)
    (Row.mk 104231 61440 208481 122880 15190250357 2500000000 62719532297819767368970208959)
    (Row.mk 208481 122880 3475 2048 15190250357 2500000000 1045385172512294695343157028) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C02
end
