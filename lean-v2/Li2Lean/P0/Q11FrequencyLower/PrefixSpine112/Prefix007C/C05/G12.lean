/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14449 10240 173407 122880 61844300659 10000000000 56098699159605452896466812871)
    (Row.mk 173407 122880 86713 61440 61844300659 10000000000 28051147635040152855654627478)
    (Row.mk 86713 61440 11563 8192 61844300659 10000000000 3740392757933921943637000241)
    (Row.mk 11563 8192 21683 15360 2473850583 400000000 7013685932049155408100652892)
    (Row.mk 21683 15360 173483 122880 2473850583 400000000 56113083532235767504437854364)
    (Row.mk 173483 122880 28917 20480 2473850583 400000000 9352779932756436793299468117) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C05
end
