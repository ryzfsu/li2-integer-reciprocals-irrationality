/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4575 4096 137269 122880 5657354483 1000000000 49235090731716554283346430573)
    (Row.mk 137269 122880 17161 15360 5657354483 1000000000 6154839200605501554739868604)
    (Row.mk 17161 15360 45769 40960 5657354483 1000000000 16414112153630780293976582351)
    (Row.mk 45769 40960 68663 61440 14146631277 2500000000 24622979649932654487039305978)
    (Row.mk 68663 61440 27469 24576 14146631277 2500000000 9849916424353336989238764200)
    (Row.mk 27469 24576 11447 10240 14146631277 2500000000 4104433743883352991971636853) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C06
end
