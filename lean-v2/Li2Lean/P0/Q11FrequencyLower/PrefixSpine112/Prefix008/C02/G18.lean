/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5981 4096 179449 122880 15458454933 2500000000 57241691871363332265249812835)
    (Row.mk 179449 122880 44867 30720 15458454933 2500000000 14311321104754995768465880176)
    (Row.mk 44867 30720 59829 40960 15458454933 2500000000 19082958985269402414242406189)
    (Row.mk 59829 40960 89753 61440 15457761761 2500000000 28626234740865025360725388342)
    (Row.mk 89753 61440 35905 24576 15457761761 2500000000 11451212399357511787992963647)
    (Row.mk 35905 24576 7481 5120 15457761761 2500000000 2385818937540949033695317772) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C02
end
