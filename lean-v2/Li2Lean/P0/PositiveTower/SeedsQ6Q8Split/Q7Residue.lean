/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

public import Li2Lean.P0.PositiveTower.SeedsQ6Q8Split.Q6Residue

@[expose] public section


set_option maxRecDepth 100000

/-! q = 6, 7, 8 finite seed boundary.

The tables are integer numerator/denominator data.  The three Boolean checks
below are closed Nat/Int computations: no Rat arithmetic, gcd, powers, or
well-founded recursion is used by the kernel.  The bridge lemmas
are named proof obligations for the tower producer; they connect the table to
the actual source matrix and will be filled by the per-q tower workers.
-/

namespace Li2Lean.P0.PositiveTower.Q6Q8

noncomputable section

open Li2Lean.P0.PositiveBase
open Li2Lean.P0.PositiveTower
open SeedTables
open SeedTablesQ6Q7

theorem tower_q7_seed_residue_bridge :
    (residueMatrix 7).det = (8 : ZMod (q6q8Prime 7)) := by
  let L : Matrix (Fin 8) (Fin 8) (ZMod (q6q8Prime 7)) := !![
    1, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0, 0, 0;
    6, 4, 1, 0, 0, 0, 0, 0;
    0, 1, 10, 1, 0, 0, 0, 0;
    9, 1, 3, 7, 1, 0, 0, 0;
    2, 1, 4, 9, 0, 1, 0, 0;
    8, 4, 8, 4, 3, 6, 1, 0;
    1, 9, 8, 6, 5, 7, 3, 1
  ]
  let U : Matrix (Fin 8) (Fin 8) (ZMod (q6q8Prime 7)) := !![
    2, 10, 2, 6, 3, 5, 6, 6;
    0, 3, 8, 4, 6, 1, 1, 3;
    0, 0, 10, 5, 10, 3, 10, 2;
    0, 0, 0, 9, 4, 2, 3, 8;
    0, 0, 0, 0, 1, 2, 3, 4;
    0, 0, 0, 0, 0, 2, 1, 4;
    0, 0, 0, 0, 0, 0, 9, 0;
    0, 0, 0, 0, 0, 0, 0, 9
  ]
  have hLU : residueMatrix 7 = L * U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L, U, residueMatrix, listMat, getN, q6q8Res,
        q6q8Prime, SeedTablesQ6Q7.res7, Matrix.mul_apply,
        Fin.sum_univ_succ, List.getD] <;> decide
  have hL : L.IsLowerTriangular := by
    decide
  have hU : U.IsUpperTriangular := by
    decide
  have hLd : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    norm_num [L, Fin.prod_univ_succ] <;> decide
  have hUd : U.det = 8 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    norm_num [U, Fin.prod_univ_succ] <;> decide
  rw [hLU, Matrix.det_mul, hLd, hUd]
  norm_num [q6q8Prime]


end

end Li2Lean.P0.PositiveTower.Q6Q8

end
