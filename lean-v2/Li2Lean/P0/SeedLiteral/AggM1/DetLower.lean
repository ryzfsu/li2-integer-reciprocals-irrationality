/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.Lower
public import Li2Lean.P0.SeedLiteral.AggM1.LDiagProduct

@[expose] public section
namespace Li2Lean.P0.SeedLiteral
set_option maxRecDepth 1000000

theorem lMat_det : lMat.det = 1 := by
  calc
    _ = ∏ i : Fin 64, lMat i i := Matrix.det_of_isLowerTriangular lMat lMat_lower
    _ = 1 := Root089SeedAggM1.lDiagProduct

end Li2Lean.P0.SeedLiteral
end
