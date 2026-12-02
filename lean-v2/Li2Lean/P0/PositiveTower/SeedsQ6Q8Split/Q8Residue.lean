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

public import Li2Lean.P0.PositiveTower.SeedsQ6Q8Split.Q7Residue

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

theorem tower_q8_seed_residue_bridge :
    (residueMatrix 8).det = (112247 : ZMod (q6q8Prime 8)) := by
  let L : Matrix (Fin 8) (Fin 8) (ZMod (q6q8Prime 8)) := !![
    1, 0, 0, 0, 0, 0, 0, 0;
    145121, 1, 0, 0, 0, 0, 0, 0;
    100399, 177640, 1, 0, 0, 0, 0, 0;
    239835, 166208, 200164, 1, 0, 0, 0, 0;
    221892, 19691, 138015, 128331, 1, 0, 0, 0;
    162773, 204724, 33564, 223143, 139579, 1, 0, 0;
    208764, 122460, 57164, 218327, 203005, 236469, 1, 0;
    85602, 57484, 213094, 41228, 166686, 89280, 5662, 1
  ]
  let U : Matrix (Fin 8) (Fin 8) (ZMod (q6q8Prime 8)) := !![
    247206, 247209, 246869, 244681, 226757, 75203, 114264, 25771;
    0, 182541, 78017, 156217, 182920, 160394, 180464, 235;
    0, 0, 19643, 10787, 237688, 231020, 103463, 68702;
    0, 0, 0, 238321, 51266, 157187, 222828, 211299;
    0, 0, 0, 0, 107253, 25085, 102933, 165216;
    0, 0, 0, 0, 0, 109371, 3956, 182800;
    0, 0, 0, 0, 0, 0, 181242, 88959;
    0, 0, 0, 0, 0, 0, 0, 125960
  ]
  have hLU : residueMatrix 8 = L * U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      decide
  have hL : L.IsLowerTriangular := by
    decide
  have hU : U.IsUpperTriangular := by
    decide
  have hLd : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    norm_num [L, Fin.prod_univ_succ]
  have hUd : U.det = 112247 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    norm_num [U, Fin.prod_univ_succ, q6q8Prime] <;> decide
  rw [hLU, Matrix.det_mul, hLd, hUd]
  norm_num


end

end Li2Lean.P0.PositiveTower.Q6Q8

end
