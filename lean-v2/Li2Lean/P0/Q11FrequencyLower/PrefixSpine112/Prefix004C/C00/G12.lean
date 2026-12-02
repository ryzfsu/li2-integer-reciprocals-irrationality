/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10611 10240 127351 122880 845778383 156250000 47341526062672717943026330999)
    (Row.mk 127351 122880 12737 12288 845778383 156250000 4734515839390815947020868159)
    (Row.mk 12737 12288 42463 40960 845778383 156250000 15782930235310732256638826473)
    (Row.mk 42463 40960 7963 7680 54144897869 10000000000 2959526437421828178138087057)
    (Row.mk 7963 7680 127427 122880 54144897869 10000000000 47356055272363741339376808536)
    (Row.mk 127427 122880 21241 20480 54144897869 10000000000 7893281254463347747747477690) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C00
end
