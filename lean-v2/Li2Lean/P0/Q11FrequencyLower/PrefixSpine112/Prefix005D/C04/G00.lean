/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1533 1280 147187 122880 29320336571 5000000000 51123993595099729944987508575)
    (Row.mk 147187 122880 73603 61440 29320336571 5000000000 25563804020084946909752899931)
    (Row.mk 73603 61440 9815 8192 29320336571 5000000000 3408748164665653666750483620)
    (Row.mk 9815 8192 36811 30720 58651404589 10000000000 12783709221136924602628746601)
    (Row.mk 36811 30720 147263 122880 58651404589 10000000000 51138451283861808039339749622)
    (Row.mk 147263 122880 24547 20480 58651404589 10000000000 8523677611321727825319597073) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C04
end
