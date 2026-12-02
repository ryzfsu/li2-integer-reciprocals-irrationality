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

public import Li2Lean.B3.H3RowResQ5ZModSplit.Point2

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 3.3. Evaluation point `t = 3`: residue determinant `1` -/

def q5rzNbar3 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 5)) := !![
  10, 0, 5, 1, 2, 2, 4, 8, 1;
  5, 7, 0, 9, 4, 8, 8, 5, 10;
  10, 8, 9, 0, 10, 2, 4, 4, 8;
  10, 5, 4, 10, 0, 5, 1, 2, 2;
  0, 0, 6, 6, 10, 4, 7, 7, 5;
  6, 1, 8, 1, 2, 3, 9, 10, 6;
  9, 8, 8, 2, 2, 10, 9, 10, 1;
  6, 8, 3, 10, 8, 2, 2, 1, 1;
  6, 4, 3, 9, 2, 8, 7, 5, 10]

def q5rzL3 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 5)) := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0;
  8, 10, 1, 0, 0, 0, 0, 0, 0;
  8, 1, 1, 1, 0, 0, 0, 0, 0;
  0, 0, 10, 0, 1, 0, 0, 0, 0;
  7, 10, 4, 8, 3, 1, 0, 0, 0;
  5, 7, 10, 0, 10, 0, 1, 0, 0;
  7, 9, 8, 3, 6, 10, 10, 1, 0;
  7, 8, 2, 6, 9, 3, 10, 3, 1]

def q5rzU3 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 5)) := !![
  4, 7, 5, 10, 6, 10, 1, 2, 0;
  0, 4, 3, 8, 1, 10, 10, 6, 0;
  0, 0, 5, 5, 7, 9, 6, 5, 8;
  0, 0, 0, 5, 10, 5, 10, 8, 5;
  0, 0, 0, 0, 6, 2, 2, 1, 2;
  0, 0, 0, 0, 0, 4, 1, 3, 5;
  0, 0, 0, 0, 0, 0, 8, 8, 0;
  0, 0, 0, 0, 0, 0, 0, 6, 3;
  0, 0, 0, 0, 0, 0, 0, 0, 10]

theorem q5rz_Nbar3 : ∀ i j : Fin 9,
    ((q5rzN0 i j - ((3 : ℕ) : ℤ) * q5rzAN i j : ℤ) : ZMod (vSeedPrime 5)) = q5rzNbar3 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | decide | decide +kernel

-- FIXED: per-entry `decide +kernel` (one 9-term dot product in `Fin p` per
-- goal, no `norm_num` proof term); original `norm_num ... <;> decide` kept as
-- the alternative alternative.
theorem q5rz_LU3 : q5rzE * q5rzNbar3 = q5rzL3 * q5rzU3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide +kernel
      | (norm_num [q5rzE, q5rzNbar3, q5rzL3, q5rzU3, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          decide)

theorem q5rz_L3_det : q5rzL3.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular q5rzL3 (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q5rz_U3_det : q5rzU3.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := q5rzU3) (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q5rz_point3 :
    seedEvalRes 5 3 * ((∏ r, q5rzD r : ℕ) : ZMod (vSeedPrime 5)) = 1 :=
  seed_point_residue q5SourceMatrixAtZeroExplicit q5rz_hsrc q5rzD q5rzN0 q5rzAN
    q5rz_hN0 q5rz_hAN q5rz_hD 3 q5rzE q5rzNbar3 q5rzL3 q5rzU3 q5rz_Nbar3 q5rz_E_det
    q5rz_LU3 q5rz_L3_det 1 q5rz_U3_det

end
end Li2Lean.B3

end
