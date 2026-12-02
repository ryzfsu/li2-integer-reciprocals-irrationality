/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4651 4096 139549 122880 28541522971 5000000000 49669714611436089180046748421)
    (Row.mk 139549 122880 8723 7680 28541522971 5000000000 3104583466354262942956939693)
    (Row.mk 8723 7680 46529 40960 28541522971 5000000000 16558985431755196974420197899)
    (Row.mk 46529 40960 69803 61440 28547763421 5000000000 24840288556115938909899740906)
    (Row.mk 69803 61440 27925 24576 28547763421 5000000000 9936839582514140766376110553)
    (Row.mk 27925 24576 11637 10240 28547763421 5000000000 4140651558023808661492501570) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C03
end
