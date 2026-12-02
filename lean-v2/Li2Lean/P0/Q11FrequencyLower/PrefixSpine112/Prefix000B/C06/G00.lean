/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1413 2560 67843 122880 3129233093 1000000000 35840759094173548414946755660)
    (Row.mk 67843 122880 33931 61440 3129233093 1000000000 17922241751943108767124790240)
    (Row.mk 33931 61440 22627 40960 3129233093 1000000000 11949402623109311819638322962)
    (Row.mk 22627 40960 3395 6144 31323353079 10000000000 1792596609525624951767882746)
    (Row.mk 3395 6144 67919 122880 31323353079 10000000000 35855656467453699213771834524)
    (Row.mk 67919 122880 11323 20480 31323353079 10000000000 5976563450027553508560537373) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C06
end
