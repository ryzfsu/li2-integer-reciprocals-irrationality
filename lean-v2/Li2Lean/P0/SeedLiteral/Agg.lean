/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.LU
public import Li2Lean.P0.SeedLiteral.AggM1.DetLower
public import Li2Lean.P0.SeedLiteral.AggM1.DetUpper

@[expose] public section
namespace Li2Lean.P0.SeedLiteral
set_option maxRecDepth 1000000

theorem p0_G32_zero_mod83 : aMat.det = 30 := by
  rw [p0_seed_lu, Matrix.det_mul, lMat_det, uMat_det]
  norm_num

#print axioms p0_G32_zero_mod83

end Li2Lean.P0.SeedLiteral
end
