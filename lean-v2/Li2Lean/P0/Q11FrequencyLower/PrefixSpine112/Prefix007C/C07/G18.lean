/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 29069 20480 174433 122880 61874602629 10000000000 56292872657334376822636744410)
    (Row.mk 174433 122880 43613 30720 61874602629 10000000000 14074117036867521440988306044)
    (Row.mk 43613 30720 58157 40960 61874602629 10000000000 18766687875392842503912938857)
    (Row.mk 58157 40960 17449 12288 61875963641 10000000000 5630365909346189125741828214)
    (Row.mk 17449 12288 174509 122880 61875963641 10000000000 56307254549322365626302617159)
    (Row.mk 174509 122880 909 640 61875963641 10000000000 293285677050844472280074096) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C07
end
