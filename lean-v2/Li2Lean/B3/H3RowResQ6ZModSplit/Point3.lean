/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com)
-/

public import Li2Lean.B3.H3RowResQ6ZModSplit.Point2

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 3.3. Evaluation point `t = 3`: residue determinant `2` -/

def q6rzNbar3 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 6)) := !![
  11, 0, 2, 12, 15, 1, 16, 11, 2;
  15, 2, 0, 5, 13, 12, 11, 6, 2;
  6, 12, 5, 0, 4, 7, 13, 2, 15;
  9, 6, 12, 5, 0, 4, 7, 13, 2;
  1, 8, 1, 12, 12, 16, 10, 9, 7;
  16, 16, 15, 11, 8, 13, 9, 3, 9;
  4, 1, 9, 4, 1, 13, 13, 7, 16;
  8, 9, 11, 9, 10, 4, 1, 13, 12;
  2, 7, 1, 11, 12, 3, 9, 8, 14]

def q6rzL3 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 6)) := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0;
  1, 1, 0, 0, 0, 0, 0, 0, 0;
  14, 15, 1, 0, 0, 0, 0, 0, 0;
  4, 2, 10, 1, 0, 0, 0, 0, 0;
  8, 0, 2, 4, 1, 0, 0, 0, 0;
  9, 7, 7, 0, 2, 1, 0, 0, 0;
  15, 3, 4, 15, 15, 6, 1, 0, 0;
  13, 13, 6, 1, 6, 6, 12, 1, 0;
  16, 8, 2, 7, 3, 0, 9, 15, 1]

def q6rzU3 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 6)) := !![
  15, 1, 11, 16, 16, 14, 12, 1, 1;
  0, 1, 6, 6, 14, 15, 16, 5, 1;
  0, 0, 16, 9, 12, 11, 13, 15, 3;
  0, 0, 0, 9, 9, 12, 1, 2, 0;
  0, 0, 0, 0, 11, 4, 3, 14, 10;
  0, 0, 0, 0, 0, 3, 15, 13, 3;
  0, 0, 0, 0, 0, 0, 8, 7, 5;
  0, 0, 0, 0, 0, 0, 0, 5, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 11]

theorem q6rz_Nbar3 : ∀ i j : Fin 9,
    ((q6rzN0 i j - ((3 : ℕ) : ℤ) * q6rzAN i j : ℤ) : ZMod (vSeedPrime 6)) = q6rzNbar3 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | decide | decide +kernel

-- FIXED: per-entry `decide +kernel` (one 9-term dot product in `Fin p` per
-- goal, no `norm_num` proof term); original `norm_num ... <;> decide` kept as
-- the alternative alternative.
theorem q6rz_LU3 : q6rzE * q6rzNbar3 = q6rzL3 * q6rzU3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide +kernel
      | (norm_num [q6rzE, q6rzNbar3, q6rzL3, q6rzU3, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          decide)

theorem q6rz_L3_det : q6rzL3.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular q6rzL3 (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q6rz_U3_det : q6rzU3.det = 2 := by
  rw [Matrix.det_of_isUpperTriangular (M := q6rzU3) (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q6rz_point3 :
    seedEvalRes 6 3 * ((∏ r, q6rzD r : ℕ) : ZMod (vSeedPrime 6)) = 2 :=
  seed_point_residue q6SourceMatrixAtZeroExplicit q6rz_hsrc q6rzD q6rzN0 q6rzAN
    q6rz_hN0 q6rz_hAN q6rz_hD 3 q6rzE q6rzNbar3 q6rzL3 q6rzU3 q6rz_Nbar3 q6rz_E_det
    q6rz_LU3 q6rz_L3_det 2 q6rz_U3_det

end
end Li2Lean.B3

end
