/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2933 2560 140803 122880 57354707651 10000000000 49908655210913862574185945311)
    (Row.mk 140803 122880 70411 61440 57354707651 10000000000 24956137485503094177435604680)
    (Row.mk 70411 61440 46947 40960 57354707651 10000000000 16638631571567179696663661711)
    (Row.mk 46947 40960 7043 6144 458935281 80000000 2495975722100174084603340285)
    (Row.mk 7043 6144 140879 122880 458935281 80000000 49923134152915582022978014071)
    (Row.mk 140879 122880 23483 20480 458935281 80000000 8321125641240234149059055347) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C06
end
