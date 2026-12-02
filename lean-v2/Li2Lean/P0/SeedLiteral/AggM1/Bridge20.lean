/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check20

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge20 (j : Fin 64) : lMat 20 j = (lRow20[j.val]! : F) := by rfl

theorem uRowBridge20 (j : Fin 64) : uMat 20 j = (uRow20[j.val]! : F) := by rfl

theorem lowerRow20 (j : Fin 64) (h : (20 : Fin 64) < j) : lMat 20 j = 0 := by
  rw [lRowBridge20, lowerNat20 j h]
  rfl

theorem upperRow20 (j : Fin 64) (h : j < (20 : Fin 64)) : uMat 20 j = 0 := by
  rw [uRowBridge20, upperNat20 j h]
  rfl

theorem lDiag20 : lMat 20 20 = 1 := by
  rw [lRowBridge20]
  change (lRow20[20]! : F) = 1
  rw [lDiagNat20]
  rfl

theorem uDiag20 : uMat 20 20 = d20 := by
  rw [uRowBridge20]
  change (uRow20[20]! : F) = d20
  rw [uDiagNat20]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
