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

public import Li2Lean.B3.H3RowResQ3ZModSplit.Point1

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 3.2. Evaluation point `t = 2`: residue determinant `10` -/

def q3rzNbar2 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 3)) := !![
  9, 0, 6, 5, 3, 3, 5, 5, 10;
  5, 4, 0, 10, 1, 5, 5, 1, 1;
  3, 7, 10, 0, 3, 8, 7, 7, 8;
  5, 7, 9, 5, 0, 7, 4, 9, 9;
  3, 5, 10, 3, 9, 9, 8, 9, 6;
  2, 9, 10, 3, 6, 10, 4, 0, 7;
  4, 4, 2, 6, 6, 9, 9, 5, 3;
  10, 1, 4, 6, 7, 1, 5, 1, 5;
  6, 4, 3, 9, 2, 8, 7, 5, 10]

def q3rzL2 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 3)) := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0;
  8, 1, 0, 0, 0, 0, 0, 0, 0;
  7, 9, 1, 0, 0, 0, 0, 0, 0;
  8, 6, 5, 1, 0, 0, 0, 0, 0;
  10, 7, 9, 7, 1, 0, 0, 0, 0;
  1, 1, 0, 7, 8, 1, 0, 0, 0;
  2, 8, 7, 5, 4, 3, 1, 0, 0;
  5, 5, 10, 2, 9, 8, 2, 1, 0;
  3, 5, 1, 6, 5, 9, 5, 4, 1]

def q3rzU2 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 3)) := !![
  2, 4, 8, 0, 9, 1, 3, 10, 2;
  0, 5, 2, 10, 6, 8, 3, 9, 7;
  0, 0, 2, 9, 7, 6, 3, 10, 8;
  0, 0, 0, 10, 0, 9, 2, 1, 10;
  0, 0, 0, 0, 3, 10, 0, 7, 3;
  0, 0, 0, 0, 0, 1, 6, 6, 3;
  0, 0, 0, 0, 0, 0, 7, 1, 3;
  0, 0, 0, 0, 0, 0, 0, 10, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 5]

theorem q3rz_Nbar2 : ∀ i j : Fin 9,
    ((q3rzN0 i j - ((2 : ℕ) : ℤ) * q3rzAN i j : ℤ) : ZMod (vSeedPrime 3)) = q3rzNbar2 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | decide | decide +kernel

-- FIXED: per-entry `decide +kernel` (one 9-term dot product in `Fin p` per
-- goal, no `norm_num` proof term); original `norm_num ... <;> decide` kept as
-- the alternative alternative.
theorem q3rz_LU2 : q3rzE * q3rzNbar2 = q3rzL2 * q3rzU2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide +kernel
      | (norm_num [q3rzE, q3rzNbar2, q3rzL2, q3rzU2, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          decide)

theorem q3rz_L2_det : q3rzL2.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular q3rzL2 (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q3rz_U2_det : q3rzU2.det = 10 := by
  rw [Matrix.det_of_isUpperTriangular (M := q3rzU2) (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q3rz_point2 :
    seedEvalRes 3 2 * ((∏ r, q3rzD r : ℕ) : ZMod (vSeedPrime 3)) = 10 :=
  seed_point_residue q3SourceMatrixAtZeroExplicit q3rz_hsrc q3rzD q3rzN0 q3rzAN
    q3rz_hN0 q3rz_hAN q3rz_hD 2 q3rzE q3rzNbar2 q3rzL2 q3rzU2 q3rz_Nbar2 q3rz_E_det
    q3rz_LU2 q3rz_L2_det 10 q3rz_U2_det

end
end Li2Lean.B3

end
