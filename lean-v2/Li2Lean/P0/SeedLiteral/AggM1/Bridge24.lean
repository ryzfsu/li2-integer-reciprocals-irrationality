/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check24

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge24 (j : Fin 64) : lMat 24 j = (lRow24[j.val]! : F) := by rfl

theorem uRowBridge24 (j : Fin 64) : uMat 24 j = (uRow24[j.val]! : F) := by rfl

theorem lowerRow24 (j : Fin 64) (h : (24 : Fin 64) < j) : lMat 24 j = 0 := by
  rw [lRowBridge24, lowerNat24 j h]
  rfl

theorem upperRow24 (j : Fin 64) (h : j < (24 : Fin 64)) : uMat 24 j = 0 := by
  rw [uRowBridge24, upperNat24 j h]
  rfl

theorem lDiag24 : lMat 24 24 = 1 := by
  rw [lRowBridge24]
  change (lRow24[24]! : F) = 1
  rw [lDiagNat24]
  rfl

theorem uDiag24 : uMat 24 24 = d24 := by
  rw [uRowBridge24]
  change (uRow24[24]! : F) = d24
  rw [uDiagNat24]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
