/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5619 5120 26975 24576 560172477 100000000 9755694153648329861708384464)
    (Row.mk 26975 24576 67447 61440 560172477 100000000 24391047911943770265002664928)
    (Row.mk 67447 61440 44971 40960 560172477 100000000 16261906953990066201049120295)
    (Row.mk 44971 40960 33733 30720 56030744211 10000000000 12197336470623384590373910779)
    (Row.mk 33733 30720 134951 122880 56030744211 10000000000 48792970885461473456224425002)
    (Row.mk 134951 122880 4499 4096 56030744211 10000000000 1626553195695930545220261099) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C01
end
