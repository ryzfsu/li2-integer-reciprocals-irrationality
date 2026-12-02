/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17071 10240 204871 122880 30282555081 5000000000 62039550662952827545388600815)
    (Row.mk 204871 122880 20489 12288 30282555081 5000000000 6204313031175281343349215962)
    (Row.mk 20489 12288 68303 40960 30282555081 5000000000 20682236650671936746941756533)
    (Row.mk 68303 40960 1601 960 30283964801 5000000000 484767887372994495681164615)
    (Row.mk 1601 960 204947 122880 30283964801 5000000000 62053869206936746187943258005)
    (Row.mk 204947 122880 34161 20480 30283964801 5000000000 10342908136932939875684575615) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C02
end
