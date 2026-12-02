/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2943 2048 176599 122880 61900022569 10000000000 56702685452448311772628587476)
    (Row.mk 176599 122880 88309 61440 61900022569 10000000000 28353139826920618786999948414)
    (Row.mk 88309 61440 58879 40960 61900022569 10000000000 18903291281350953902475856162)
    (Row.mk 58879 40960 11041 7680 61899907153 10000000000 3544591751442831875163567825)
    (Row.mk 11041 7680 35335 24576 61899907153 10000000000 11343412438188141548760913759)
    (Row.mk 35335 24576 29449 20480 61899907153 10000000000 9453442724603529944988965069) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C04
end
