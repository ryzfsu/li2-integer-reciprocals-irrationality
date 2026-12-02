/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17793 10240 42707 24576 61090740037 10000000000 12734201497479293654638230300)
    (Row.mk 42707 24576 106777 61440 61090740037 10000000000 31837291695685147710575631507)
    (Row.mk 106777 61440 71191 40960 61090740037 10000000000 21226053095815553832127050076)
    (Row.mk 71191 40960 26699 15360 61094739581 10000000000 7960216896953362111024773778)
    (Row.mk 26699 15360 213611 122880 61094739581 10000000000 63685311055912331684180456746)
    (Row.mk 213611 122880 7121 4096 61094739581 10000000000 2122962897610143189008435887) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C05
end
