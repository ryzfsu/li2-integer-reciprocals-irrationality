/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 35453 20480 212737 122880 61035377029 10000000000 63520812371423626920910561985)
    (Row.mk 212737 122880 53189 30720 61035377029 10000000000 15881097152074042455075365469)
    (Row.mk 53189 30720 14185 8192 61035377029 10000000000 4235197655814340111790698659)
    (Row.mk 14185 8192 106397 61440 61039291883 10000000000 31765770529090882815666906532)
    (Row.mk 106397 61440 212813 122880 61039291883 10000000000 63535117271197504519074196020)
    (Row.mk 212813 122880 2217 1280 61039291883 10000000000 661861390377746467397172140) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C03
end
