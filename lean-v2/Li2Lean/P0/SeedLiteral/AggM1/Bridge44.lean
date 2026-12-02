/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check44

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge44 (j : Fin 64) : lMat 44 j = (lRow44[j.val]! : F) := by rfl

theorem uRowBridge44 (j : Fin 64) : uMat 44 j = (uRow44[j.val]! : F) := by rfl

theorem lowerRow44 (j : Fin 64) (h : (44 : Fin 64) < j) : lMat 44 j = 0 := by
  rw [lRowBridge44, lowerNat44 j h]
  rfl

theorem upperRow44 (j : Fin 64) (h : j < (44 : Fin 64)) : uMat 44 j = 0 := by
  rw [uRowBridge44, upperNat44 j h]
  rfl

theorem lDiag44 : lMat 44 44 = 1 := by
  rw [lRowBridge44]
  change (lRow44[44]! : F) = 1
  rw [lDiagNat44]
  rfl

theorem uDiag44 : uMat 44 44 = d44 := by
  rw [uRowBridge44]
  change (uRow44[44]! : F) = d44
  rw [uDiagNat44]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
