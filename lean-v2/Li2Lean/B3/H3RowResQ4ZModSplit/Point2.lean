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

public import Li2Lean.B3.H3RowResQ4ZModSplit.Point1

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 3.2. Evaluation point `t = 2`: residue determinant `21` -/

def q4rzNbar2 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 4)) := !![
  17, 0, 1, 10, 12, 16, 18, 13, 18;
  21, 10, 0, 6, 14, 3, 4, 16, 9;
  16, 8, 6, 0, 22, 13, 11, 7, 5;
  6, 5, 14, 22, 0, 4, 17, 2, 18;
  1, 1, 2, 10, 17, 20, 14, 22, 18;
  11, 7, 0, 17, 11, 22, 2, 22, 11;
  2, 16, 15, 22, 22, 2, 19, 8, 10;
  19, 16, 19, 17, 22, 7, 13, 20, 19;
  18, 12, 9, 21, 6, 15, 16, 4, 22]

def q4rzL2 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 4)) := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0;
  12, 1, 0, 0, 0, 0, 0, 0, 0;
  19, 13, 1, 0, 0, 0, 0, 0, 0;
  10, 3, 3, 1, 0, 0, 0, 0, 0;
  17, 14, 2, 15, 1, 0, 0, 0, 0;
  3, 14, 12, 13, 2, 1, 0, 0, 0;
  11, 12, 18, 10, 18, 19, 1, 0, 0;
  1, 0, 2, 20, 10, 12, 22, 1, 0;
  7, 19, 2, 0, 7, 12, 1, 19, 1]

def q4rzU2 : Matrix (Fin 9) (Fin 9) (ZMod (vSeedPrime 4)) := !![
  19, 16, 16, 9, 11, 18, 14, 21, 5;
  0, 2, 15, 13, 20, 17, 20, 17, 18;
  0, 0, 13, 5, 13, 2, 14, 8, 21;
  0, 0, 0, 16, 21, 20, 5, 16, 12;
  0, 0, 0, 0, 14, 0, 14, 22, 11;
  0, 0, 0, 0, 0, 21, 17, 17, 4;
  0, 0, 0, 0, 0, 0, 13, 22, 2;
  0, 0, 0, 0, 0, 0, 0, 20, 13;
  0, 0, 0, 0, 0, 0, 0, 0, 11]

theorem q4rz_Nbar2 : ∀ i j : Fin 9,
    ((q4rzN0 i j - ((2 : ℕ) : ℤ) * q4rzAN i j : ℤ) : ZMod (vSeedPrime 4)) = q4rzNbar2 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | decide | decide +kernel

-- FIXED: per-entry `decide +kernel` (one 9-term dot product in `Fin p` per
-- goal, no `norm_num` proof term); original `norm_num ... <;> decide` kept as
-- the alternative alternative.
theorem q4rz_LU2 : q4rzE * q4rzNbar2 = q4rzL2 * q4rzU2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide +kernel
      | (norm_num [q4rzE, q4rzNbar2, q4rzL2, q4rzU2, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          decide)

theorem q4rz_L2_det : q4rzL2.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular q4rzL2 (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q4rz_U2_det : q4rzU2.det = 21 := by
  rw [Matrix.det_of_isUpperTriangular (M := q4rzU2) (by first | decide | decide +kernel)]
  first
    | decide
    | decide +kernel

theorem q4rz_point2 :
    seedEvalRes 4 2 * ((∏ r, q4rzD r : ℕ) : ZMod (vSeedPrime 4)) = 21 :=
  seed_point_residue q4SourceMatrixAtZeroExplicit q4rz_hsrc q4rzD q4rzN0 q4rzAN
    q4rz_hN0 q4rz_hAN q4rz_hD 2 q4rzE q4rzNbar2 q4rzL2 q4rzU2 q4rz_Nbar2 q4rz_E_det
    q4rz_LU2 q4rz_L2_det 21 q4rz_U2_det

end
end Li2Lean.B3

end
