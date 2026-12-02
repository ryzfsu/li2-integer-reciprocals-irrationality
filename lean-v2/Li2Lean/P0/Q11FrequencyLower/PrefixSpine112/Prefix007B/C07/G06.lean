/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 28423 20480 170557 122880 61707844551 10000000000 55559150539563162612483211085)
    (Row.mk 170557 122880 10661 7680 61707844551 10000000000 3472671775466512450227281301)
    (Row.mk 10661 7680 11373 8192 61707844551 10000000000 3704423084231950977765872945)
    (Row.mk 11373 8192 85307 61440 61711263219 10000000000 27784972053805333829898094194)
    (Row.mk 85307 61440 170633 122880 61711263219 10000000000 55573541939860716236842067378)
    (Row.mk 170633 122880 14221 10240 61711263219 10000000000 4631428313352643153802584778) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C07
end
