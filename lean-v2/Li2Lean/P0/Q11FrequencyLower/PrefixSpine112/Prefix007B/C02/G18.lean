/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 28081 20480 33701 24576 12313557411 2000000000 11034102068703410496762863920)
    (Row.mk 33701 24576 42131 30720 12313557411 2000000000 13793527377205906162375028810)
    (Row.mk 42131 30720 56181 40960 12313557411 2000000000 18392569553997094284123805472)
    (Row.mk 56181 40960 84281 61440 7696513467 1250000000 27590653901511201171491057305)
    (Row.mk 84281 61440 168581 122880 7696513467 1250000000 55184906931919357744225510528)
    (Row.mk 168581 122880 1405 1024 7696513467 1250000000 459904217072371025429535011) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C02
end
