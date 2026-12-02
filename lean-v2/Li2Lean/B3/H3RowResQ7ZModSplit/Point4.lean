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

public import Li2Lean.B3.H3RowResQ7ZModSplit.Point3

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 3.4. Evaluation point `t = 4`: residue determinant `8` -/

def q7rzNbar4 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 7)) := !![
  10, 0, 15, 6, 11, 14, 13, 6, 5;
  4, 15, 0, 14, 9, 8, 4, 11, 9;
  13, 6, 14, 0, 4, 5, 12, 6, 8;
  3, 9, 12, 11, 0, 8, 10, 7, 12;
  11, 16, 9, 3, 4, 7, 8, 11, 14;
  13, 10, 6, 8, 13, 2, 2, 7, 2;
  0, 6, 11, 11, 12, 5, 0, 13, 13;
  3, 8, 3, 12, 1, 15, 11, 2, 9;
  2, 7, 1, 11, 12, 3, 9, 8, 14]

def q7rzL4 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 7)) := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0;
  14, 1, 0, 0, 0, 0, 0, 0, 0;
  3, 14, 1, 0, 0, 0, 0, 0, 0;
  2, 4, 3, 1, 0, 0, 0, 0, 0;
  13, 9, 2, 10, 1, 0, 0, 0, 0;
  3, 12, 8, 11, 15, 1, 0, 0, 0;
  0, 14, 5, 16, 11, 16, 1, 0, 0;
  2, 13, 0, 7, 6, 16, 5, 1, 0;
  7, 5, 14, 7, 0, 2, 7, 14, 1]

def q7rzU4 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 7)) := !![
  10, 0, 15, 6, 11, 14, 13, 6, 5;
  0, 15, 11, 15, 8, 16, 9, 12, 7;
  0, 0, 2, 10, 12, 11, 0, 7, 14;
  0, 0, 0, 11, 12, 2, 16, 11, 0;
  0, 0, 0, 0, 2, 13, 6, 7, 11;
  0, 0, 0, 0, 0, 7, 14, 5, 0;
  0, 0, 0, 0, 0, 0, 8, 4, 13;
  0, 0, 0, 0, 0, 0, 0, 6, 15;
  0, 0, 0, 0, 0, 0, 0, 0, 8]

theorem q7rz_Nbar4 : ∀ i j : Fin 9,
    ((q7rzN0 i j - ((4 : ℕ) : ℤ) * q7rzAN i j : ℤ) : ZMod (vSeedPrime 7)) = q7rzNbar4 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | decide | decide +kernel

-- FIXED: per-entry `decide +kernel` (one 9-term dot product in `Fin p` per
-- goal, no `norm_num` proof term); original `norm_num ... <;> decide` kept as
-- the alternative alternative.
theorem q7rz_LU4 : q7rzE * q7rzNbar4 = q7rzL4 * q7rzU4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide +kernel
      | (norm_num [q7rzE, q7rzNbar4, q7rzL4, q7rzU4, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          decide)

theorem q7rz_L4_det : q7rzL4.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular q7rzL4 (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q7rz_U4_det : q7rzU4.det = 8 := by
  rw [Matrix.det_of_isUpperTriangular (M := q7rzU4) (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q7rz_point4 :
    seedEvalRes 7 4 * ((∏ r, q7rzD r : ℕ) : ZMod (vSeedPrime 7)) = 8 :=
  seed_point_residue q7SourceMatrixAtZeroExplicit q7rz_hsrc q7rzD q7rzN0 q7rzAN
    q7rz_hN0 q7rz_hAN q7rz_hD 4 q7rzE q7rzNbar4 q7rzL4 q7rzU4 q7rz_Nbar4 q7rz_E_det
    q7rz_LU4 q7rz_L4_det 8 q7rz_U4_det

end
end Li2Lean.B3

end
