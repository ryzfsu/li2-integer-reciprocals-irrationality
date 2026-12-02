/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13423 10240 32219 24576 60823972679 10000000000 10753177209517748810270372180)
    (Row.mk 32219 24576 80557 61440 60823972679 10000000000 26884745067319076479344741651)
    (Row.mk 80557 61440 53711 40960 60823972679 10000000000 17924364736190755496934694889)
    (Row.mk 53711 40960 1259 960 6083095079 1000000000 420130455229638449839350017)
    (Row.mk 1259 960 161171 122880 6083095079 1000000000 53780302317105154439885346289)
    (Row.mk 161171 122880 5373 4096 6083095079 1000000000 1792796878390306685708349023) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C02
end
