/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check14

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge14 (j : Fin 64) : lMat 14 j = (lRow14[j.val]! : F) := by rfl

theorem uRowBridge14 (j : Fin 64) : uMat 14 j = (uRow14[j.val]! : F) := by rfl

theorem lowerRow14 (j : Fin 64) (h : (14 : Fin 64) < j) : lMat 14 j = 0 := by
  rw [lRowBridge14, lowerNat14 j h]
  rfl

theorem upperRow14 (j : Fin 64) (h : j < (14 : Fin 64)) : uMat 14 j = 0 := by
  rw [uRowBridge14, upperNat14 j h]
  rfl

theorem lDiag14 : lMat 14 14 = 1 := by
  rw [lRowBridge14]
  change (lRow14[14]! : F) = 1
  rw [lDiagNat14]
  rfl

theorem uDiag14 : uMat 14 14 = d14 := by
  rw [uRowBridge14]
  change (uRow14[14]! : F) = d14
  rw [uDiagNat14]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
