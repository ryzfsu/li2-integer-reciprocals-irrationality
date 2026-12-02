/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check21

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge21 (j : Fin 64) : lMat 21 j = (lRow21[j.val]! : F) := by rfl

theorem uRowBridge21 (j : Fin 64) : uMat 21 j = (uRow21[j.val]! : F) := by rfl

theorem lowerRow21 (j : Fin 64) (h : (21 : Fin 64) < j) : lMat 21 j = 0 := by
  rw [lRowBridge21, lowerNat21 j h]
  rfl

theorem upperRow21 (j : Fin 64) (h : j < (21 : Fin 64)) : uMat 21 j = 0 := by
  rw [uRowBridge21, upperNat21 j h]
  rfl

theorem lDiag21 : lMat 21 21 = 1 := by
  rw [lRowBridge21]
  change (lRow21[21]! : F) = 1
  rw [lDiagNat21]
  rfl

theorem uDiag21 : uMat 21 21 = d21 := by
  rw [uRowBridge21]
  change (uRow21[21]! : F) = d21
  rw [uDiagNat21]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
