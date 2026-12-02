/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 693 512 166339 122880 3069330193 500000000 54760125321265482757952463806)
    (Row.mk 166339 122880 83179 61440 3069330193 500000000 27381862943069336006381163222)
    (Row.mk 83179 61440 55459 40960 3069330193 500000000 18255775479532666863153465569)
    (Row.mk 55459 40960 41599 30720 30695891273 5000000000 13692731744661479172405828014)
    (Row.mk 41599 30720 33283 24576 30695891273 5000000000 10954905501256973572534178469)
    (Row.mk 33283 24576 27739 20480 30695891273 5000000000 9129688003586216834347669101) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C06
end
