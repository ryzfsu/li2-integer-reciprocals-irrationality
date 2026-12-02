/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check42

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge42 (j : Fin 64) : lMat 42 j = (lRow42[j.val]! : F) := by rfl

theorem uRowBridge42 (j : Fin 64) : uMat 42 j = (uRow42[j.val]! : F) := by rfl

theorem lowerRow42 (j : Fin 64) (h : (42 : Fin 64) < j) : lMat 42 j = 0 := by
  rw [lRowBridge42, lowerNat42 j h]
  rfl

theorem upperRow42 (j : Fin 64) (h : j < (42 : Fin 64)) : uMat 42 j = 0 := by
  rw [uRowBridge42, upperNat42 j h]
  rfl

theorem lDiag42 : lMat 42 42 = 1 := by
  rw [lRowBridge42]
  change (lRow42[42]! : F) = 1
  rw [lDiagNat42]
  rfl

theorem uDiag42 : uMat 42 42 = d42 := by
  rw [uRowBridge42]
  change (uRow42[42]! : F) = d42
  rw [uDiagNat42]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
