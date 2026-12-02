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

public import Li2Lean.B3.H3RowResQ5ZModSplit.Point1

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 3.2. Evaluation point `t = 2`: residue determinant `6` -/

def q5rzNbar2 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 5)) := !![
  10, 0, 5, 1, 2, 2, 4, 8, 1;
  5, 7, 0, 9, 4, 8, 8, 5, 10;
  10, 8, 9, 0, 10, 2, 4, 4, 8;
  10, 5, 4, 10, 0, 5, 1, 2, 2;
  0, 9, 6, 6, 10, 4, 7, 7, 5;
  6, 1, 6, 1, 2, 3, 9, 10, 6;
  9, 8, 8, 5, 2, 10, 9, 10, 1;
  6, 8, 3, 10, 10, 2, 2, 1, 1;
  6, 4, 3, 9, 2, 8, 7, 5, 10]

def q5rzL2 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 5)) := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0;
  8, 10, 1, 0, 0, 0, 0, 0, 0;
  8, 1, 1, 1, 0, 0, 0, 0, 0;
  0, 5, 7, 6, 1, 0, 0, 0, 0;
  7, 10, 8, 4, 9, 1, 0, 0, 0;
  5, 7, 10, 5, 3, 8, 1, 0, 0;
  7, 9, 8, 3, 10, 6, 1, 1, 0;
  7, 8, 2, 6, 6, 3, 7, 1, 1]

def q5rzU2 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 5)) := !![
  4, 7, 5, 10, 6, 10, 1, 2, 0;
  0, 4, 3, 8, 3, 10, 10, 6, 0;
  0, 0, 5, 5, 9, 9, 6, 5, 8;
  0, 0, 0, 5, 6, 5, 10, 8, 5;
  0, 0, 0, 0, 6, 4, 9, 4, 7;
  0, 0, 0, 0, 0, 2, 8, 4, 2;
  0, 0, 0, 0, 0, 0, 8, 0, 2;
  0, 0, 0, 0, 0, 0, 0, 3, 3;
  0, 0, 0, 0, 0, 0, 0, 0, 9]

theorem q5rz_Nbar2 : ∀ i j : Fin 9,
    ((q5rzN0 i j - ((2 : ℕ) : ℤ) * q5rzAN i j : ℤ) : ZMod (vSeedPrime 5)) = q5rzNbar2 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | decide | decide +kernel

-- FIXED: per-entry `decide +kernel` (one 9-term dot product in `Fin p` per
-- goal, no `norm_num` proof term); original `norm_num ... <;> decide` kept as
-- the alternative alternative.
theorem q5rz_LU2 : q5rzE * q5rzNbar2 = q5rzL2 * q5rzU2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide +kernel
      | (norm_num [q5rzE, q5rzNbar2, q5rzL2, q5rzU2, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          decide)

theorem q5rz_L2_det : q5rzL2.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular q5rzL2 (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q5rz_U2_det : q5rzU2.det = 6 := by
  rw [Matrix.det_of_isUpperTriangular (M := q5rzU2) (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q5rz_point2 :
    seedEvalRes 5 2 * ((∏ r, q5rzD r : ℕ) : ZMod (vSeedPrime 5)) = 6 :=
  seed_point_residue q5SourceMatrixAtZeroExplicit q5rz_hsrc q5rzD q5rzN0 q5rzAN
    q5rz_hN0 q5rz_hAN q5rz_hD 2 q5rzE q5rzNbar2 q5rzL2 q5rzU2 q5rz_Nbar2 q5rz_E_det
    q5rz_LU2 q5rz_L2_det 6 q5rz_U2_det

end
end Li2Lean.B3

end
