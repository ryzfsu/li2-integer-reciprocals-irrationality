/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 28271 20480 33929 24576 30824802567 5000000000 11077287771401962995333071473)
    (Row.mk 33929 24576 2651 1920 30824802567 5000000000 865469332783818221772936235)
    (Row.mk 2651 1920 56561 40960 30824802567 5000000000 18464545242440471554151563522)
    (Row.mk 56561 40960 84851 61440 61653437047 10000000000 27698617072241649171574178627)
    (Row.mk 84851 61440 169721 122880 61653437047 10000000000 55400832549652354579854808389)
    (Row.mk 169721 122880 2829 2048 61653437047 10000000000 923407182380515335031133049) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C05
end
