/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 33971 20480 40769 24576 12103226209 2000000000 12369247381846508120878018532)
    (Row.mk 40769 24576 25483 15360 12103226209 2000000000 7731227127654197810653577148)
    (Row.mk 25483 15360 67961 40960 12103226209 2000000000 20617799041539112352029185007)
    (Row.mk 67961 40960 101951 61440 7564845247 1250000000 30928488609692650274076326941)
    (Row.mk 101951 61440 203921 122880 7564845247 1250000000 61860557305538968842639986888)
    (Row.mk 203921 122880 3399 2048 7564845247 1250000000 1031068956384663957848321664) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C00
end
