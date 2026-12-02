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

public import Li2Lean.B3.H3RowResQ5ZModSplit.Point0

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 3.1. Evaluation point `t = 1`: residue determinant `9` -/

def q5rzNbar1 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 5)) := !![
  10, 0, 5, 1, 2, 2, 4, 8, 1;
  5, 7, 0, 9, 4, 8, 8, 5, 10;
  10, 8, 9, 0, 10, 2, 4, 4, 8;
  10, 5, 4, 10, 0, 5, 1, 2, 2;
  0, 7, 6, 6, 10, 4, 7, 7, 5;
  6, 1, 4, 1, 2, 3, 9, 10, 6;
  9, 8, 8, 8, 2, 10, 9, 10, 1;
  6, 8, 3, 10, 1, 2, 2, 1, 1;
  6, 4, 3, 9, 2, 8, 7, 5, 10]

def q5rzL1 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 5)) := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0;
  8, 10, 1, 0, 0, 0, 0, 0, 0;
  8, 1, 1, 1, 0, 0, 0, 0, 0;
  0, 10, 4, 1, 1, 0, 0, 0, 0;
  7, 10, 1, 0, 10, 1, 0, 0, 0;
  5, 7, 10, 10, 8, 9, 1, 0, 0;
  7, 9, 8, 3, 9, 7, 10, 1, 0;
  7, 8, 2, 6, 9, 7, 5, 4, 1]

def q5rzU1 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 5)) := !![
  4, 7, 5, 10, 6, 10, 1, 2, 0;
  0, 4, 3, 8, 5, 10, 10, 6, 0;
  0, 0, 5, 5, 0, 9, 6, 5, 8;
  0, 0, 0, 5, 2, 5, 10, 8, 5;
  0, 0, 0, 0, 2, 6, 5, 7, 1;
  0, 0, 0, 0, 0, 6, 0, 4, 10;
  0, 0, 0, 0, 0, 0, 9, 0, 4;
  0, 0, 0, 0, 0, 0, 0, 9, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 4]

theorem q5rz_Nbar1 : ∀ i j : Fin 9,
    ((q5rzN0 i j - ((1 : ℕ) : ℤ) * q5rzAN i j : ℤ) : ZMod (vSeedPrime 5)) = q5rzNbar1 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | decide | decide +kernel

-- FIXED: per-entry `decide +kernel` (one 9-term dot product in `Fin p` per
-- goal, no `norm_num` proof term); original `norm_num ... <;> decide` kept as
-- the alternative alternative.
theorem q5rz_LU1 : q5rzE * q5rzNbar1 = q5rzL1 * q5rzU1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide +kernel
      | (norm_num [q5rzE, q5rzNbar1, q5rzL1, q5rzU1, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          decide)

theorem q5rz_L1_det : q5rzL1.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular q5rzL1 (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q5rz_U1_det : q5rzU1.det = 9 := by
  rw [Matrix.det_of_isUpperTriangular (M := q5rzU1) (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q5rz_point1 :
    seedEvalRes 5 1 * ((∏ r, q5rzD r : ℕ) : ZMod (vSeedPrime 5)) = 9 :=
  seed_point_residue q5SourceMatrixAtZeroExplicit q5rz_hsrc q5rzD q5rzN0 q5rzAN
    q5rz_hN0 q5rz_hAN q5rz_hD 1 q5rzE q5rzNbar1 q5rzL1 q5rzU1 q5rz_Nbar1 q5rz_E_det
    q5rz_LU1 q5rz_L1_det 9 q5rz_U1_det

end
end Li2Lean.B3

end
