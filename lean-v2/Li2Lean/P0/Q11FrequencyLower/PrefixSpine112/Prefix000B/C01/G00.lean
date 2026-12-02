/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2731 5120 65563 122880 15010269657 5000000000 35393504393898986881794355975)
    (Row.mk 65563 122880 32791 61440 15010269657 5000000000 17698617109030772687439410202)
    (Row.mk 32791 61440 21867 40960 15010269657 5000000000 11800321332084583384858894094)
    (Row.mk 21867 40960 3281 6144 7513288629 2500000000 1770234686424506486857100233)
    (Row.mk 3281 6144 65639 122880 7513288629 2500000000 35408423414785206338433935456)
    (Row.mk 65639 122880 10943 20480 7513288629 2500000000 5902025509192249312903839479) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C01
end
