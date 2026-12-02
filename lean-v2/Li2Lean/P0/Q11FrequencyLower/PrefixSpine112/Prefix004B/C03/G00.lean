/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5201 5120 124843 122880 53454515573 10000000000 46861887950024238609076550895)
    (Row.mk 124843 122880 62431 61440 53454515573 10000000000 23432761428260483975791650477)
    (Row.mk 62431 61440 41627 40960 53454515573 10000000000 15623052581070130114587152278)
    (Row.mk 41627 40960 6245 6144 26735058749 5000000000 2343639630504855691542858892)
    (Row.mk 6245 6144 124919 122880 26735058749 5000000000 46876427457185745003757765686)
    (Row.mk 124919 122880 20823 20480 26735058749 5000000000 7813343714080148166595823787) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C03
end
