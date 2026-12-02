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

public import Li2Lean.B3.H3RowResQ5ZModSplit.Point4

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 4. Inverse Vandermonde modulo 11 and the residue row -/

def q5rzW : Matrix (Fin 5) (Fin 5) (ZMod (vSeedPrime 5)) := !![
  1, 0, 0, 0, 0;
  8, 4, 8, 5, 8;
  1, 3, 2, 5, 0;
  6, 7, 9, 3, 8;
  6, 9, 3, 9, 6]

-- VERIFIED: the entries `((t : ℕ) : ZMod p) ^ j` use `Fin.npow`, i.e. core
-- `Nat.powMod` (`@[semireducible]`, documented to reduce under `decide`);
-- master precedent `(2 : ZMod 11) ^ 2 * 3 = 1` by `decide` (`V/NegativeTwoSeed`).
-- FIXED: `norm_num` alternative evaluates the powers without `Nat.powMod`.
theorem q5rz_hW : q5rzW * seedVandermonde (vSeedPrime 5) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide
      | decide +kernel
      | (norm_num [q5rzW, seedVandermonde, Matrix.mul_apply, Matrix.one_apply,
          Fin.sum_univ_succ] <;> decide)

-- VERIFIED: `vSeedResidueRow` is a literal match on `(q, ⟨k, _⟩)`
-- (`B3/ActualFrobeniusProducer.lean:57`); master decides it in
-- `vSeedResidueRow_lt_prime`.
theorem q5rz_hrow : Matrix.mulVec q5rzW ![9 * q5rzDinv, 9 * q5rzDinv, 6 * q5rzDinv, 1 * q5rzDinv, 7 * q5rzDinv] =
    fun i => (vSeedResidueRow 5 i : ZMod (vSeedPrime 5)) := by
  funext i
  fin_cases i <;> first | decide | decide +kernel
  -- values: W * e = [5, 2, 5, 8, 7], e = [5, 5, 7, 3, 10].

theorem q5_row_residue_zmod : ∀ i : Fin 5,
    vSeedCoeffResidue 5 i.val = (vSeedResidueRow 5 i : ZMod (vSeedPrime 5)) :=
  vSeedRowResidue_of_zmod (q := 5) (by first | norm_num [vSeedPrime] | decide)
    ((∏ r, q5rzD r : ℕ) : ZMod (vSeedPrime 5)) q5rzDinv q5rz_hDinv
    9 9 6 1 7
    q5rz_point0 q5rz_point1 q5rz_point2 q5rz_point3 q5rz_point4 q5rzW q5rz_hW q5rz_hrow

end
end Li2Lean.B3

#print axioms Li2Lean.B3.q5_row_residue_zmod

end
