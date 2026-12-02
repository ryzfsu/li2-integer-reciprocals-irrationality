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

public import Li2Lean.B3.H3RowResQ5ZModSplit.Point3

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 3.4. Evaluation point `t = 4`: residue determinant `7` -/

def q5rzNbar4 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 5)) := !![
  10, 0, 5, 1, 2, 2, 4, 8, 1;
  5, 7, 0, 9, 4, 8, 8, 5, 10;
  10, 8, 9, 0, 10, 2, 4, 4, 8;
  10, 5, 4, 10, 0, 5, 1, 2, 2;
  0, 2, 6, 6, 10, 4, 7, 7, 5;
  6, 1, 10, 1, 2, 3, 9, 10, 6;
  9, 8, 8, 10, 2, 10, 9, 10, 1;
  6, 8, 3, 10, 6, 2, 2, 1, 1;
  6, 4, 3, 9, 2, 8, 7, 5, 10]

def q5rzL4 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 5)) := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0;
  8, 10, 1, 0, 0, 0, 0, 0, 0;
  8, 1, 1, 1, 0, 0, 0, 0, 0;
  0, 6, 2, 5, 1, 0, 0, 0, 0;
  7, 10, 0, 1, 0, 1, 0, 0, 0;
  5, 7, 10, 6, 5, 3, 1, 0, 0;
  7, 9, 8, 3, 6, 2, 2, 1, 0;
  7, 8, 2, 6, 3, 2, 10, 0, 1]

def q5rzU4 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 5)) := !![
  4, 7, 5, 10, 6, 10, 1, 2, 0;
  0, 4, 3, 8, 10, 10, 10, 6, 0;
  0, 0, 5, 5, 5, 9, 6, 5, 8;
  0, 0, 0, 5, 3, 5, 10, 8, 5;
  0, 0, 0, 0, 2, 0, 6, 9, 8;
  0, 0, 0, 0, 0, 4, 2, 5, 1;
  0, 0, 0, 0, 0, 0, 9, 9, 2;
  0, 0, 0, 0, 0, 0, 0, 7, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 6]

theorem q5rz_Nbar4 : ∀ i j : Fin 9,
    ((q5rzN0 i j - ((4 : ℕ) : ℤ) * q5rzAN i j : ℤ) : ZMod (vSeedPrime 5)) = q5rzNbar4 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | decide | decide +kernel

-- FIXED: per-entry `decide +kernel` (one 9-term dot product in `Fin p` per
-- goal, no `norm_num` proof term); original `norm_num ... <;> decide` kept as
-- the alternative alternative.
theorem q5rz_LU4 : q5rzE * q5rzNbar4 = q5rzL4 * q5rzU4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide +kernel
      | (norm_num [q5rzE, q5rzNbar4, q5rzL4, q5rzU4, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          decide)

theorem q5rz_L4_det : q5rzL4.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular q5rzL4 (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q5rz_U4_det : q5rzU4.det = 7 := by
  rw [Matrix.det_of_isUpperTriangular (M := q5rzU4) (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q5rz_point4 :
    seedEvalRes 5 4 * ((∏ r, q5rzD r : ℕ) : ZMod (vSeedPrime 5)) = 7 :=
  seed_point_residue q5SourceMatrixAtZeroExplicit q5rz_hsrc q5rzD q5rzN0 q5rzAN
    q5rz_hN0 q5rz_hAN q5rz_hD 4 q5rzE q5rzNbar4 q5rzL4 q5rzU4 q5rz_Nbar4 q5rz_E_det
    q5rz_LU4 q5rz_L4_det 7 q5rz_U4_det

end
end Li2Lean.B3

end
