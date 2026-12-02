/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check00

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge00 (j : Fin 64) : lMat 0 j = (lRow00[j.val]! : F) := by rfl

theorem uRowBridge00 (j : Fin 64) : uMat 0 j = (uRow00[j.val]! : F) := by rfl

theorem lowerRow00 (j : Fin 64) (h : (0 : Fin 64) < j) : lMat 0 j = 0 := by
  rw [lRowBridge00, lowerNat00 j h]
  rfl

theorem upperRow00 (j : Fin 64) (h : j < (0 : Fin 64)) : uMat 0 j = 0 := by
  rw [uRowBridge00, upperNat00 j h]
  rfl

theorem lDiag00 : lMat 0 0 = 1 := by
  rw [lRowBridge00]
  change (lRow00[0]! : F) = 1
  rw [lDiagNat00]
  rfl

theorem uDiag00 : uMat 0 0 = d00 := by
  rw [uRowBridge00]
  change (uRow00[0]! : F) = d00
  rw [uDiagNat00]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
