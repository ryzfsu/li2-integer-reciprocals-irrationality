/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 14439 20480 86653 122880 40255143331 10000000000 39508264334702548385406813173)
    (Row.mk 86653 122880 5417 7680 40255143331 10000000000 2469496927084748043340508926)
    (Row.mk 5417 7680 28897 40960 40255143331 10000000000 13171879099652395252864937607)
    (Row.mk 28897 40960 8671 12288 40279289007 10000000000 3951932373151544916804577202)
    (Row.mk 8671 12288 86729 122880 40279289007 10000000000 39523010131040004975158825855)
    (Row.mk 86729 122880 7229 10240 40279289007 10000000000 3293891374795007975097985553) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C07
end
