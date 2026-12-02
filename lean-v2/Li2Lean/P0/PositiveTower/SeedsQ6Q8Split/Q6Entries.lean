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

public import Li2Lean.P0.PositiveTower.SeedsQ6Q8Split.Core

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

private theorem tower_q6_seed_entry_row0 (j : Fin 8) :
    seedMatrix 6 (0 : Fin 8) j =
      (getI (q6q8Num 6) (0 : Fin 8) j : Rat) /
        (getN (q6q8Den 6) (0 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, num6, den6, Nat.choose,
      Finset.sum_range_succ, getI, getN,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q6_seed_entry_row1 (j : Fin 8) :
    seedMatrix 6 (1 : Fin 8) j =
      (getI (q6q8Num 6) (1 : Fin 8) j : Rat) /
        (getN (q6q8Den 6) (1 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, num6, den6, Nat.choose,
      Finset.sum_range_succ, getI, getN,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q6_seed_entry_row2 (j : Fin 8) :
    seedMatrix 6 (2 : Fin 8) j =
      (getI (q6q8Num 6) (2 : Fin 8) j : Rat) /
        (getN (q6q8Den 6) (2 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, num6, den6, Nat.choose,
      Finset.sum_range_succ, getI, getN,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q6_seed_entry_row3 (j : Fin 8) :
    seedMatrix 6 (3 : Fin 8) j =
      (getI (q6q8Num 6) (3 : Fin 8) j : Rat) /
        (getN (q6q8Den 6) (3 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, num6, den6, Nat.choose,
      Finset.sum_range_succ, getI, getN,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q6_seed_entry_row4 (j : Fin 8) :
    seedMatrix 6 (4 : Fin 8) j =
      (getI (q6q8Num 6) (4 : Fin 8) j : Rat) /
        (getN (q6q8Den 6) (4 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, num6, den6, Nat.choose,
      Finset.sum_range_succ, getI, getN,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q6_seed_entry_row5 (j : Fin 8) :
    seedMatrix 6 (5 : Fin 8) j =
      (getI (q6q8Num 6) (5 : Fin 8) j : Rat) /
        (getN (q6q8Den 6) (5 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, num6, den6, Nat.choose,
      Finset.sum_range_succ, getI, getN,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q6_seed_entry_row6 (j : Fin 8) :
    seedMatrix 6 (6 : Fin 8) j =
      (getI (q6q8Num 6) (6 : Fin 8) j : Rat) /
        (getN (q6q8Den 6) (6 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, num6, den6, Nat.choose,
      Finset.sum_range_succ, getI, getN,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q6_seed_entry_row7 (j : Fin 8) :
    seedMatrix 6 (7 : Fin 8) j =
      (getI (q6q8Num 6) (7 : Fin 8) j : Rat) /
        (getN (q6q8Den 6) (7 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, num6, den6, Nat.choose,
      Finset.sum_range_succ, getI, getN,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

theorem tower_q6_seed_entry_table (i j : Fin 8) :
    seedMatrix 6 i j =
      (getI (q6q8Num 6) i j : Rat) /
        (getN (q6q8Den 6) i j : Rat) := by
  fin_cases i
  · exact tower_q6_seed_entry_row0 j
  · exact tower_q6_seed_entry_row1 j
  · exact tower_q6_seed_entry_row2 j
  · exact tower_q6_seed_entry_row3 j
  · exact tower_q6_seed_entry_row4 j
  · exact tower_q6_seed_entry_row5 j
  · exact tower_q6_seed_entry_row6 j
  · exact tower_q6_seed_entry_row7 j


end

end Li2Lean.P0.PositiveTower.Q6Q8

end
