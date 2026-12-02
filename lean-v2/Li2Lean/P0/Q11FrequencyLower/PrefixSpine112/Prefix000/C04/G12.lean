/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5291 10240 63511 122880 14404469089 5000000000 34990409629086711766629472696)
    (Row.mk 63511 122880 6353 12288 14404469089 5000000000 3499414450494339529072080749)
    (Row.mk 6353 12288 21183 40960 14404469089 5000000000 11665959777740929953167404601)
    (Row.mk 21183 40960 3973 7680 28843788177 10000000000 2187600882121257849970823907)
    (Row.mk 3973 7680 63587 122880 28843788177 10000000000 35005348847110625943749601019)
    (Row.mk 63587 122880 10601 20480 28843788177 10000000000 5834847255458251272540155016) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C04
end
