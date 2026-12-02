/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 13261 20480 15917 24576 37136496109 10000000000 7626902152861723345941428432)
    (Row.mk 15917 24576 19901 30720 37136496109 10000000000 9534552558032207159185988175)
    (Row.mk 19901 30720 26541 40960 37136496109 10000000000 12713969887731671804638404750)
    (Row.mk 26541 40960 39821 61440 18581344653 5000000000 19072804528758935239670784040)
    (Row.mk 39821 61440 79661 122880 18581344653 5000000000 38149308415108082997129857952)
    (Row.mk 79661 122880 83 128 18581344653 5000000000 39742716391642018624519215) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C07
end
