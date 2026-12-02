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

public import Li2Lean.B3.H3RowResQ6ZModSplit.Point3

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 3.4. Evaluation point `t = 4`: residue determinant `7` -/

def q6rzNbar4 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 6)) := !![
  11, 0, 2, 12, 15, 1, 16, 11, 2;
  15, 2, 0, 5, 13, 12, 11, 6, 2;
  6, 12, 5, 0, 4, 7, 13, 2, 15;
  9, 6, 12, 5, 0, 4, 7, 13, 2;
  1, 9, 1, 12, 12, 16, 10, 9, 7;
  16, 16, 4, 11, 8, 13, 9, 3, 9;
  4, 1, 9, 7, 1, 13, 13, 7, 16;
  8, 9, 11, 9, 1, 4, 1, 13, 12;
  2, 7, 1, 11, 12, 3, 9, 8, 14]

def q6rzL4 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 6)) := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0;
  1, 1, 0, 0, 0, 0, 0, 0, 0;
  14, 15, 1, 0, 0, 0, 0, 0, 0;
  4, 2, 10, 1, 0, 0, 0, 0, 0;
  8, 1, 8, 12, 1, 0, 0, 0, 0;
  9, 7, 1, 4, 4, 1, 0, 0, 0;
  15, 3, 4, 8, 4, 3, 1, 0, 0;
  13, 13, 6, 6, 2, 8, 7, 1, 0;
  16, 8, 2, 12, 15, 2, 15, 6, 1]

def q6rzU4 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 6)) := !![
  15, 1, 11, 2, 16, 14, 12, 1, 1;
  0, 1, 6, 3, 14, 15, 16, 5, 1;
  0, 0, 16, 12, 12, 11, 13, 15, 3;
  0, 0, 0, 7, 9, 12, 1, 2, 0;
  0, 0, 0, 0, 6, 14, 3, 5, 8;
  0, 0, 0, 0, 0, 7, 15, 1, 9;
  0, 0, 0, 0, 0, 0, 8, 14, 12;
  0, 0, 0, 0, 0, 0, 0, 6, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 6]

theorem q6rz_Nbar4 : ∀ i j : Fin 9,
    ((q6rzN0 i j - ((4 : ℕ) : ℤ) * q6rzAN i j : ℤ) : ZMod (vSeedPrime 6)) = q6rzNbar4 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | decide | decide +kernel

-- FIXED: per-entry `decide +kernel` (one 9-term dot product in `Fin p` per
-- goal, no `norm_num` proof term); original `norm_num ... <;> decide` kept as
-- the alternative alternative.
theorem q6rz_LU4 : q6rzE * q6rzNbar4 = q6rzL4 * q6rzU4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide +kernel
      | (norm_num [q6rzE, q6rzNbar4, q6rzL4, q6rzU4, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          decide)

theorem q6rz_L4_det : q6rzL4.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular q6rzL4 (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q6rz_U4_det : q6rzU4.det = 7 := by
  rw [Matrix.det_of_isUpperTriangular (M := q6rzU4) (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q6rz_point4 :
    seedEvalRes 6 4 * ((∏ r, q6rzD r : ℕ) : ZMod (vSeedPrime 6)) = 7 :=
  seed_point_residue q6SourceMatrixAtZeroExplicit q6rz_hsrc q6rzD q6rzN0 q6rzAN
    q6rz_hN0 q6rz_hAN q6rz_hD 4 q6rzE q6rzNbar4 q6rzL4 q6rzU4 q6rz_Nbar4 q6rz_E_det
    q6rz_LU4 q6rz_L4_det 7 q6rz_U4_det

end
end Li2Lean.B3

end
