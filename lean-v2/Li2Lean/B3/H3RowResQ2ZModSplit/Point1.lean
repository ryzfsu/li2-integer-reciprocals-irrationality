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

public import Li2Lean.B3.H3RowResQ2ZModSplit.Point0

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 3.1. Evaluation point `t = 1`: residue determinant `8` -/

def q2rzNbar1 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 2)) := !![
  10, 0, 2, 10, 2, 3, 0, 4, 6;
  4, 5, 0, 1, 5, 1, 7, 0, 2;
  3, 3, 1, 0, 9, 1, 9, 8, 0;
  4, 2, 2, 8, 0, 6, 8, 6, 9;
  10, 10, 10, 8, 8, 9, 2, 0, 4;
  10, 10, 0, 6, 7, 5, 0, 9, 3;
  3, 7, 8, 4, 7, 6, 1, 2, 1;
  2, 9, 1, 9, 3, 8, 10, 2, 8;
  6, 4, 3, 9, 2, 8, 7, 5, 10]

def q2rzL1 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 2)) := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0;
  3, 1, 0, 0, 0, 0, 0, 0, 0;
  5, 4, 1, 0, 0, 0, 0, 0, 0;
  10, 1, 4, 1, 0, 0, 0, 0, 0;
  2, 6, 8, 0, 1, 0, 0, 0, 0;
  2, 6, 1, 2, 0, 1, 0, 0, 0;
  5, 5, 1, 1, 3, 9, 1, 0, 0;
  7, 9, 8, 6, 10, 3, 2, 1, 0;
  10, 2, 9, 7, 5, 6, 0, 0, 1]

def q2rzU1 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 2)) := !![
  5, 4, 5, 8, 4, 0, 7, 9, 5;
  0, 4, 7, 10, 4, 1, 8, 6, 9;
  0, 0, 3, 8, 6, 8, 8, 5, 5;
  0, 0, 0, 5, 1, 3, 7, 2, 4;
  0, 0, 0, 0, 5, 5, 8, 5, 10;
  0, 0, 0, 0, 0, 7, 4, 1, 3;
  0, 0, 0, 0, 0, 0, 5, 6, 8;
  0, 0, 0, 0, 0, 0, 0, 10, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 10]

theorem q2rz_Nbar1 : ∀ i j : Fin 9,
    ((q2rzN0 i j - ((1 : ℕ) : ℤ) * q2rzAN i j : ℤ) : ZMod (vSeedPrime 2)) = q2rzNbar1 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | decide | decide +kernel

-- FIXED: per-entry `decide +kernel` (one 9-term dot product in `Fin p` per
-- goal, no `norm_num` proof term); original `norm_num ... <;> decide` kept as
-- the alternative alternative.
theorem q2rz_LU1 : q2rzE * q2rzNbar1 = q2rzL1 * q2rzU1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide +kernel
      | (norm_num [q2rzE, q2rzNbar1, q2rzL1, q2rzU1, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          decide)

theorem q2rz_L1_det : q2rzL1.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular q2rzL1 (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q2rz_U1_det : q2rzU1.det = 8 := by
  rw [Matrix.det_of_isUpperTriangular (M := q2rzU1) (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q2rz_point1 :
    seedEvalRes 2 1 * ((∏ r, q2rzD r : ℕ) : ZMod (vSeedPrime 2)) = 8 :=
  seed_point_residue q2SourceMatrixAtZeroExplicit q2rz_hsrc q2rzD q2rzN0 q2rzAN
    q2rz_hN0 q2rz_hAN q2rz_hD 1 q2rzE q2rzNbar1 q2rzL1 q2rzU1 q2rz_Nbar1 q2rz_E_det
    q2rz_LU1 q2rz_L1_det 8 q2rz_U1_det

end
end Li2Lean.B3

end
