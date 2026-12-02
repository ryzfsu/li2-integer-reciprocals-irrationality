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

public import Li2Lean.P0.PositiveTower.SeedsQ6Q8Split.Q7Entries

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

private theorem tower_q8_seed_entry_row0 (j : Fin 8) :
    seedMatrix 8 (0 : Fin 8) j =
      (getI (q6q8Num 8) (0 : Fin 8) j : Rat) /
        (getN (q6q8Den 8) (0 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, getI, getN,
      SeedTables.num8, SeedTables.den8, Nat.choose,
      Finset.sum_range_succ, Finset.sum_range_zero,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q8_seed_entry_row1 (j : Fin 8) :
    seedMatrix 8 (1 : Fin 8) j =
      (getI (q6q8Num 8) (1 : Fin 8) j : Rat) /
        (getN (q6q8Den 8) (1 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, getI, getN,
      SeedTables.num8, SeedTables.den8, Nat.choose,
      Finset.sum_range_succ, Finset.sum_range_zero,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q8_seed_entry_row2 (j : Fin 8) :
    seedMatrix 8 (2 : Fin 8) j =
      (getI (q6q8Num 8) (2 : Fin 8) j : Rat) /
        (getN (q6q8Den 8) (2 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, getI, getN,
      SeedTables.num8, SeedTables.den8, Nat.choose,
      Finset.sum_range_succ, Finset.sum_range_zero,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q8_seed_entry_row3 (j : Fin 8) :
    seedMatrix 8 (3 : Fin 8) j =
      (getI (q6q8Num 8) (3 : Fin 8) j : Rat) /
        (getN (q6q8Den 8) (3 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, getI, getN,
      SeedTables.num8, SeedTables.den8, Nat.choose,
      Finset.sum_range_succ, Finset.sum_range_zero,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q8_seed_entry_row4 (j : Fin 8) :
    seedMatrix 8 (4 : Fin 8) j =
      (getI (q6q8Num 8) (4 : Fin 8) j : Rat) /
        (getN (q6q8Den 8) (4 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, getI, getN,
      SeedTables.num8, SeedTables.den8, Nat.choose,
      Finset.sum_range_succ, Finset.sum_range_zero,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q8_seed_entry_row5 (j : Fin 8) :
    seedMatrix 8 (5 : Fin 8) j =
      (getI (q6q8Num 8) (5 : Fin 8) j : Rat) /
        (getN (q6q8Den 8) (5 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, getI, getN,
      SeedTables.num8, SeedTables.den8, Nat.choose,
      Finset.sum_range_succ, Finset.sum_range_zero,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q8_seed_entry_row6 (j : Fin 8) :
    seedMatrix 8 (6 : Fin 8) j =
      (getI (q6q8Num 8) (6 : Fin 8) j : Rat) /
        (getN (q6q8Den 8) (6 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, getI, getN,
      SeedTables.num8, SeedTables.den8, Nat.choose,
      Finset.sum_range_succ, Finset.sum_range_zero,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

private theorem tower_q8_seed_entry_row7 (j : Fin 8) :
    seedMatrix 8 (7 : Fin 8) j =
      (getI (q6q8Num 8) (7 : Fin 8) j : Rat) /
        (getN (q6q8Den 8) (7 : Fin 8) j : Rat) := by
  fin_cases j <;>
    norm_num [seedMatrix, q6q8Num, q6q8Den, getI, getN,
      SeedTables.num8, SeedTables.den8, Nat.choose,
      Finset.sum_range_succ, Finset.sum_range_zero,
      p0MatrixQ, p0CQ, p0BQ, p0BQQ, p0TQ, p0UQ, p0Q, p0AQ]

theorem tower_q8_seed_entry_table (i j : Fin 8) :
    seedMatrix 8 i j =
      (getI (q6q8Num 8) i j : Rat) /
        (getN (q6q8Den 8) i j : Rat) := by
  fin_cases i
  · exact tower_q8_seed_entry_row0 j
  · exact tower_q8_seed_entry_row1 j
  · exact tower_q8_seed_entry_row2 j
  · exact tower_q8_seed_entry_row3 j
  · exact tower_q8_seed_entry_row4 j
  · exact tower_q8_seed_entry_row5 j
  · exact tower_q8_seed_entry_row6 j
  · exact tower_q8_seed_entry_row7 j


end

end Li2Lean.P0.PositiveTower.Q6Q8

end
