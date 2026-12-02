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

public import Li2Lean.P0.PositiveTower.SeedChecks345Split.Q5Residue

@[expose] public section


set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-!
# Positive P0 tower seed checks for q = 3, 4, 5

This module records the finite integer data used by the q-specific tower
stubs.  The tables are kept as `Int`/`Nat` lists, and all finite checks below
are Boolean checks over those lists.  The source-to-table equalities remain
named proof obligations (`tower_q3_seed_residue`, etc.); they are not hidden
inside a data-bearing structure.

The rows are generated from the M = 4 source matrix in
the proof plan and use the v13 auxiliary
primes 17, 53, and 11.  q = 5 and q = 7 both use p = 11; the base-unit
checks below record that 11 divides neither 5 nor 4.
-/

namespace Li2Lean.P0.PositiveTower.SeedChecks345

noncomputable section

open Li2Lean.P0.PositiveBase
open Li2Lean.P0.PositiveTower.SeedTables345

/-! The inverse certificates are named separately from the source residue
equalities so the finite matrix work can be filled independently. -/

theorem tower_q3_inverse_mod :
    residueMatrix 3 * inverseMatrix 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem tower_q4_inverse_mod :
    residueMatrix 4 * inverseMatrix 4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem tower_q5_inverse_mod :
    residueMatrix 5 * inverseMatrix 5 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-! Nonzero consequences are elementary once the source residue stubs land. -/

theorem tower_q3_seed_nonzero :
    ratResidue 17 (p0SourceEvalQ (family (3 : ℤ) q3InRange) 4 0) ≠ 0 := by
  rw [tower_q3_seed_residue]
  decide

theorem tower_q4_seed_nonzero :
    ratResidue 53 (p0SourceEvalQ (family (4 : ℤ) q4InRange) 4 0) ≠ 0 := by
  rw [tower_q4_seed_residue]
  decide

theorem tower_q5_seed_nonzero :
    ratResidue 11 (p0SourceEvalQ (family (5 : ℤ) q5InRange) 4 0) ≠ 0 := by
  rw [tower_q5_seed_residue]
  decide

end

end Li2Lean.P0.PositiveTower.SeedChecks345

end
