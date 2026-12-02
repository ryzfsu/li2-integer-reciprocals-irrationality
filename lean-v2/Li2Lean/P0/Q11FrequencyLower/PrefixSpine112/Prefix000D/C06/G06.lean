/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 12539 20480 75253 122880 17545361123 5000000000 37290050694673009357735915822)
    (Row.mk 75253 122880 9409 15360 17545361123 5000000000 4661719853793162440829266484)
    (Row.mk 9409 15360 25097 40960 17545361123 5000000000 12432488975569971482829805763)
    (Row.mk 25097 40960 7531 12288 17559191017 5000000000 3730117498377857680880015916)
    (Row.mk 7531 12288 75329 122880 17559191017 5000000000 37304883001563004507981129502)
    (Row.mk 75329 122880 6279 10240 17559191017 5000000000 3109049248339575888655400584) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C06
end
