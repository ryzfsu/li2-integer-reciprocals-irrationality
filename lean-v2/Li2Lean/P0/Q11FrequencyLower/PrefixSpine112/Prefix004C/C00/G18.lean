/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 21241 20480 25493 24576 5415996737 1000000000 9472663952400540632384646055)
    (Row.mk 25493 24576 31871 30720 5415996737 1000000000 11841737994509001714487899326)
    (Row.mk 31871 30720 42501 40960 5415996737 1000000000 15790194724961470563081979550)
    (Row.mk 42501 40960 63761 61440 10835004999 2000000000 23687108176276165196722240129)
    (Row.mk 63761 61440 127541 122880 10835004999 2000000000 47377848511044174331693418447)
    (Row.mk 127541 122880 1063 1024 10835004999 2000000000 394845672086369612409936435) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C00
end
