/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 32489 20480 194953 122880 60275287869 10000000000 60169772325568889385586710943)
    (Row.mk 194953 122880 48743 30720 60275287869 10000000000 15043339160224884370396804831)
    (Row.mk 48743 30720 64997 40960 60275287869 10000000000 20058980315624133147584907094)
    (Row.mk 64997 40960 19501 12288 12055089553 2000000000 6018052524348914729680583147)
    (Row.mk 19501 12288 195029 122880 12055089553 2000000000 60184109530751452668779194499)
    (Row.mk 195029 122880 8127 5120 12055089553 2000000000 2507820575360874449214916024) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C04
end
