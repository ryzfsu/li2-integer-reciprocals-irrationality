/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13461 10240 161551 122880 30439646843 5000000000 53852380522282581644262566223)
    (Row.mk 161551 122880 16157 12288 30439646843 5000000000 5385598429529124723993453725)
    (Row.mk 16157 12288 53863 40960 30439646843 5000000000 17953196018415902193849940605)
    (Row.mk 53863 40960 20201 15360 60886127447 10000000000 6732898975269322434253170196)
    (Row.mk 20201 15360 161627 122880 60886127447 10000000000 53866795536014485011721649001)
    (Row.mk 161627 122880 26941 20480 60886127447 10000000000 8978399876138340263114456721) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C03
end
