/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 12577 20480 75481 122880 35201236629 10000000000 37334545731010549252502686341)
    (Row.mk 75481 122880 3775 6144 35201236629 10000000000 1866912669788169110913458409)
    (Row.mk 3775 6144 25173 40960 35201236629 10000000000 12447320340449632298984217056)
    (Row.mk 25173 40960 37769 61440 3522881339 1000000000 18672834303889379358891575014)
    (Row.mk 37769 61440 75557 122880 3522881339 1000000000 37349376155064628354817344523)
    (Row.mk 75557 122880 3149 5120 3522881339 1000000000 1556378485967423405392530681) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C06
end
