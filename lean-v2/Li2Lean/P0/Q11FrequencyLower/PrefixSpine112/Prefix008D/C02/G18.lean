/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 31729 20480 190393 122880 60354609459 10000000000 59309262060469626311081285539)
    (Row.mk 190393 122880 47603 30720 60354609459 10000000000 14828212167745266676897450396)
    (Row.mk 47603 30720 63477 40960 60354609459 10000000000 19772145090573832184403035131)
    (Row.mk 63477 40960 19045 12288 30176116483 5000000000 5932002186269268816928582518)
    (Row.mk 19045 12288 190469 122880 30176116483 5000000000 59323608443896413443735172711)
    (Row.mk 190469 122880 7937 5120 30176116483 5000000000 2471966458972268492965619788) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C02
end
