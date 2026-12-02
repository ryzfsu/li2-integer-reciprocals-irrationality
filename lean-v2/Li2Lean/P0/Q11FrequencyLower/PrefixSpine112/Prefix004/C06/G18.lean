/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 20481 20480 24581 24576 10583405671 2000000000 9298204518683832898464975007)
    (Row.mk 24581 24576 30731 30720 10583405671 2000000000 11623664886183731601502140939)
    (Row.mk 30731 30720 40981 40960 10583405671 2000000000 15499432158588537803428607233)
    (Row.mk 40981 40960 61481 61440 26466515699 5000000000 23250966693257992505838838114)
    (Row.mk 61481 61440 122981 122880 26466515699 5000000000 46505570276990799201323922722)
    (Row.mk 122981 122880 1025 1024 26466515699 5000000000 387576726226623437129969713) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C06
end
