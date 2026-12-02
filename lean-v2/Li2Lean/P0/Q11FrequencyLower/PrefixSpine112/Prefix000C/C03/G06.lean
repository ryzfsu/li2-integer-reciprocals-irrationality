/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 11703 20480 70237 122880 260544739 80000000 36309690516865469817363512212)
    (Row.mk 70237 122880 4391 7680 260544739 80000000 2269588090950066329607367531)
    (Row.mk 4391 7680 4685 8192 260544739 80000000 2421141890063913474753571590)
    (Row.mk 4685 8192 35147 61440 32597836331 10000000000 18160423602075735522011683275)
    (Row.mk 35147 61440 70313 122880 32597836331 10000000000 36324566014792441220215561761)
    (Row.mk 70313 122880 5861 10240 32597836331 10000000000 3027357065241223360468759219) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C03
end
