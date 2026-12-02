/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check15

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge15 (j : Fin 64) : lMat 15 j = (lRow15[j.val]! : F) := by rfl

theorem uRowBridge15 (j : Fin 64) : uMat 15 j = (uRow15[j.val]! : F) := by rfl

theorem lowerRow15 (j : Fin 64) (h : (15 : Fin 64) < j) : lMat 15 j = 0 := by
  rw [lRowBridge15, lowerNat15 j h]
  rfl

theorem upperRow15 (j : Fin 64) (h : j < (15 : Fin 64)) : uMat 15 j = 0 := by
  rw [uRowBridge15, upperNat15 j h]
  rfl

theorem lDiag15 : lMat 15 15 = 1 := by
  rw [lRowBridge15]
  change (lRow15[15]! : F) = 1
  rw [lDiagNat15]
  rfl

theorem uDiag15 : uMat 15 15 = d15 := by
  rw [uRowBridge15]
  change (uRow15[15]! : F) = d15
  rw [uDiagNat15]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
