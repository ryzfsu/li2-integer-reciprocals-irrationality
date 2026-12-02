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

public import Li2Lean.B3.H3RowResQ3ZModSplit.Point4

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 4. Inverse Vandermonde modulo 11 and the residue row -/

def q3rzW : Matrix (Fin 5) (Fin 5) (ZMod (vSeedPrime 3)) := !![
  1, 0, 0, 0, 0;
  8, 4, 8, 5, 8;
  1, 3, 2, 5, 0;
  6, 7, 9, 3, 8;
  6, 9, 3, 9, 6]

-- VERIFIED: the entries `((t : ℕ) : ZMod p) ^ j` use `Fin.npow`, i.e. core
-- `Nat.powMod` (`@[semireducible]`, documented to reduce under `decide`);
-- master precedent `(2 : ZMod 11) ^ 2 * 3 = 1` by `decide` (`V/NegativeTwoSeed`).
-- FIXED: `norm_num` alternative evaluates the powers without `Nat.powMod`.
theorem q3rz_hW : q3rzW * seedVandermonde (vSeedPrime 3) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide
      | decide +kernel
      | (norm_num [q3rzW, seedVandermonde, Matrix.mul_apply, Matrix.one_apply,
          Fin.sum_univ_succ] <;> decide)

-- VERIFIED: `vSeedResidueRow` is a literal match on `(q, ⟨k, _⟩)`
-- (`B3/ActualFrobeniusProducer.lean:57`); master decides it in
-- `vSeedResidueRow_lt_prime`.
theorem q3rz_hrow : Matrix.mulVec q3rzW ![9 * q3rzDinv, 6 * q3rzDinv, 10 * q3rzDinv, 8 * q3rzDinv, 5 * q3rzDinv] =
    fun i => (vSeedResidueRow 3 i : ZMod (vSeedPrime 3)) := by
  funext i
  fin_cases i <;> first | decide | decide +kernel
  -- values: W * e = [1, 4, 6, 7, 1], e = [1, 8, 6, 7, 3].

theorem q3_row_residue_zmod : ∀ i : Fin 5,
    vSeedCoeffResidue 3 i.val = (vSeedResidueRow 3 i : ZMod (vSeedPrime 3)) :=
  vSeedRowResidue_of_zmod (q := 3) (by first | norm_num [vSeedPrime] | decide)
    ((∏ r, q3rzD r : ℕ) : ZMod (vSeedPrime 3)) q3rzDinv q3rz_hDinv
    9 6 10 8 5
    q3rz_point0 q3rz_point1 q3rz_point2 q3rz_point3 q3rz_point4 q3rzW q3rz_hW q3rz_hrow

end
end Li2Lean.B3

#print axioms Li2Lean.B3.q3_row_residue_zmod

end
