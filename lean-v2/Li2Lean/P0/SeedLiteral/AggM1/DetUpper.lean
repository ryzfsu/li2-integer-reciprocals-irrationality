/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.Upper
public import Li2Lean.P0.SeedLiteral.AggM1.UDiagProduct

@[expose] public section
namespace Li2Lean.P0.SeedLiteral
set_option maxRecDepth 1000000

theorem uMat_det : uMat.det = 30 := by
  calc
    _ = ∏ i : Fin 64, uMat i i := Matrix.det_of_isUpperTriangular uMat_upper
    _ = 30 := Root089SeedAggM1.uDiagProduct

end Li2Lean.P0.SeedLiteral
end
