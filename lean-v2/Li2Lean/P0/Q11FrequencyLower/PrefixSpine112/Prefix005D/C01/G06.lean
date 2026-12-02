/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 24319 20480 145933 122880 14600288771 2500000000 50885406328177397555449296619)
    (Row.mk 145933 122880 4561 3840 14600288771 2500000000 1590281930852920621295466585)
    (Row.mk 4561 3840 48657 40960 14600288771 2500000000 16964212410312898482531096668)
    (Row.mk 48657 40960 14599 12288 58412183723 10000000000 5089625265911640119024219356)
    (Row.mk 14599 12288 146009 122880 58412183723 10000000000 50899868071829873094948269896)
    (Row.mk 146009 122880 12169 10240 58412183723 10000000000 4241956955756867183064552975) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C01
end
