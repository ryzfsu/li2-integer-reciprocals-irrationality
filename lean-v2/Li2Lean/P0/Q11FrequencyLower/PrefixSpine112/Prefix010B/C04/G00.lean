/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2217 1280 212851 122880 15260803229 2500000000 63542269673381576909325454452)
    (Row.mk 212851 122880 21287 12288 15260803229 2500000000 6354584586255259455636295575)
    (Row.mk 21287 12288 70963 40960 15260803229 2500000000 21183140681259351808631951799)
    (Row.mk 70963 40960 53227 30720 15261785027 2500000000 15888249554264825206905833842)
    (Row.mk 53227 30720 212927 122880 15261785027 2500000000 63556574382397671766376406075)
    (Row.mk 212927 122880 35491 20480 15261785027 2500000000 10593358423299084823700891399) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C04
end
