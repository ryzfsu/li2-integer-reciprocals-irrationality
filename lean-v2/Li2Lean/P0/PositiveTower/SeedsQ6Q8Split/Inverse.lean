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

public import Li2Lean.P0.PositiveTower.SeedsQ6Q8Split.Q8Entries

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

theorem tower_q6_inverse_mod :
    residueMatrix 6 * inverseMatrix 6 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem tower_q7_inverse_mod :
    residueMatrix 7 * inverseMatrix 7 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem tower_q8_inverse_mod :
    residueMatrix 8 * inverseMatrix 8 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-! These are the exact determinant/residue interfaces consumed by the
parametric tower assembly.  They are intentionally separate from the finite
Bool checks: a check is not silently treated as a proof about p0MatrixQ. -/


end

end Li2Lean.P0.PositiveTower.Q6Q8

end
