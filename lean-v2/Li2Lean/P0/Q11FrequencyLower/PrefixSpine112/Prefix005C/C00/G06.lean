/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4727 4096 141829 122880 57572400043 10000000000 50104098879970832978540649324)
    (Row.mk 141829 122880 17731 15360 57572400043 10000000000 6263464719963102697061017902)
    (Row.mk 17731 15360 47289 40960 57572400043 10000000000 16703778874410984872399557312)
    (Row.mk 47289 40960 70943 61440 57584372489 10000000000 25057477735279371417942482251)
    (Row.mk 70943 61440 28381 24576 57584372489 10000000000 10023714860337139187612649543)
    (Row.mk 28381 24576 11827 10240 57584372489 10000000000 4176849426384776883328026108) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C00
end
