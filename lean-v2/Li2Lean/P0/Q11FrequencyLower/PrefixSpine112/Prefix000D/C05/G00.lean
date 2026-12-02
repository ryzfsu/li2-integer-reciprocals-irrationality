/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3111 5120 74683 122880 34812967601 10000000000 37178788288094290101069564869)
    (Row.mk 74683 122880 37351 61440 34812967601 10000000000 18591248804235861627539160795)
    (Row.mk 37351 61440 24907 40960 34812967601 10000000000 12395402296395854353562279839)
    (Row.mk 24907 40960 3737 6144 34840838469 10000000000 1859495806512683846351083933)
    (Row.mk 3737 6144 74759 122880 34840838469 10000000000 37193625331681927402334261715)
    (Row.mk 74759 122880 12463 20480 34840838469 10000000000 6199555748914028696091813887) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C05
end
