/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1799 1280 172723 122880 30909136271 5000000000 55969231473879624671860728216)
    (Row.mk 172723 122880 86371 61440 30909136271 5000000000 27986414000752878601417844172)
    (Row.mk 86371 61440 57587 40960 30909136271 5000000000 18658808172501751201880078632)
    (Row.mk 57587 40960 8639 6144 12364122431 2000000000 2799001051094017739477685799)
    (Row.mk 8639 6144 172799 122880 12364122431 2000000000 55983617514633301080770754382)
    (Row.mk 172799 122880 28803 20480 12364122431 2000000000 9331202332627722037098864909) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C04
end
