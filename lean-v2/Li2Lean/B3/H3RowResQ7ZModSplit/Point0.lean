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

public import Li2Lean.B3.H3RowResQ7ZModSplit.Base

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 3.0. Evaluation point `t = 0`: residue determinant `9` -/

def q7rzNbar0 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 7)) := !![
  10, 0, 15, 6, 11, 14, 13, 6, 5;
  4, 15, 0, 14, 9, 8, 4, 11, 9;
  13, 6, 14, 0, 4, 5, 12, 6, 8;
  3, 9, 12, 11, 0, 8, 10, 7, 12;
  11, 2, 9, 3, 4, 7, 8, 11, 14;
  13, 10, 11, 8, 13, 2, 2, 7, 2;
  0, 6, 11, 16, 12, 5, 0, 13, 13;
  3, 8, 3, 12, 0, 15, 11, 2, 9;
  2, 7, 1, 11, 12, 3, 9, 8, 14]

def q7rzL0 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 7)) := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0;
  14, 1, 0, 0, 0, 0, 0, 0, 0;
  3, 14, 1, 0, 0, 0, 0, 0, 0;
  2, 4, 3, 1, 0, 0, 0, 0, 0;
  13, 16, 6, 3, 1, 0, 0, 0, 0;
  3, 12, 2, 1, 16, 1, 0, 0, 0;
  0, 14, 5, 1, 2, 14, 1, 0, 0;
  2, 13, 0, 7, 6, 2, 10, 1, 0;
  7, 5, 14, 7, 0, 8, 6, 6, 1]

def q7rzU0 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 7)) := !![
  10, 0, 15, 6, 11, 14, 13, 6, 5;
  0, 15, 11, 15, 8, 16, 9, 12, 7;
  0, 0, 2, 10, 12, 11, 0, 7, 14;
  0, 0, 0, 11, 12, 2, 16, 11, 0;
  0, 0, 0, 0, 16, 7, 4, 6, 8;
  0, 0, 0, 0, 0, 6, 13, 13, 2;
  0, 0, 0, 0, 0, 0, 8, 13, 5;
  0, 0, 0, 0, 0, 0, 0, 7, 10;
  0, 0, 0, 0, 0, 0, 0, 0, 16]

theorem q7rz_Nbar0 : ∀ i j : Fin 9,
    ((q7rzN0 i j - ((0 : ℕ) : ℤ) * q7rzAN i j : ℤ) : ZMod (vSeedPrime 7)) = q7rzNbar0 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | decide | decide +kernel

-- FIXED: per-entry `decide +kernel` (one 9-term dot product in `Fin p` per
-- goal, no `norm_num` proof term); original `norm_num ... <;> decide` kept as
-- the alternative alternative.
theorem q7rz_LU0 : q7rzE * q7rzNbar0 = q7rzL0 * q7rzU0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide +kernel
      | (norm_num [q7rzE, q7rzNbar0, q7rzL0, q7rzU0, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          decide)

theorem q7rz_L0_det : q7rzL0.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular q7rzL0 (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q7rz_U0_det : q7rzU0.det = 9 := by
  rw [Matrix.det_of_isUpperTriangular (M := q7rzU0) (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q7rz_point0 :
    seedEvalRes 7 0 * ((∏ r, q7rzD r : ℕ) : ZMod (vSeedPrime 7)) = 9 :=
  seed_point_residue q7SourceMatrixAtZeroExplicit q7rz_hsrc q7rzD q7rzN0 q7rzAN
    q7rz_hN0 q7rz_hAN q7rz_hD 0 q7rzE q7rzNbar0 q7rzL0 q7rzU0 q7rz_Nbar0 q7rz_E_det
    q7rz_LU0 q7rz_L0_det 9 q7rz_U0_det

end
end Li2Lean.B3

end
