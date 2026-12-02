/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5867 4096 176029 122880 3094941991 500000000 56594854200788776824671640217)
    (Row.mk 176029 122880 11003 7680 3094941991 500000000 3537403046163248516758771473)
    (Row.mk 11003 7680 58689 40960 3094941991 500000000 18867347755063281542805279012)
    (Row.mk 58689 40960 88043 61440 61899145279 10000000000 28302818890262262090970632700)
    (Row.mk 88043 61440 35221 24576 61899145279 10000000000 11321846456923631330869506245)
    (Row.mk 35221 24576 14677 10240 61899145279 10000000000 4717735564789406935052700948) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C03
end
