/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4339 2560 208291 122880 15187722689 2500000000 62683751313900641571140142920)
    (Row.mk 208291 122880 20831 12288 15187722689 2500000000 6268732944951978930055527814)
    (Row.mk 20831 12288 69443 40960 15187722689 2500000000 20896969192287480251139425161)
    (Row.mk 69443 40960 52087 30720 60754252921 10000000000 15673621423982503252317024258)
    (Row.mk 52087 30720 208367 122880 60754252921 10000000000 62698063806723922820881277254)
    (Row.mk 208367 122880 34731 20480 60754252921 10000000000 10450273651540931102394504564) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C02
end
