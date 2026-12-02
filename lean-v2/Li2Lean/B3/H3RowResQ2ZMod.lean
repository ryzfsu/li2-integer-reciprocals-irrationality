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

public import Li2Lean.B3.H3RowResQ2ZModSplit.Point4

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 4. Inverse Vandermonde modulo 11 and the residue row -/

def q2rzW : Matrix (Fin 5) (Fin 5) (ZMod (vSeedPrime 2)) := !![
  1, 0, 0, 0, 0;
  8, 4, 8, 5, 8;
  1, 3, 2, 5, 0;
  6, 7, 9, 3, 8;
  6, 9, 3, 9, 6]

-- VERIFIED: the entries `((t : ℕ) : ZMod p) ^ j` use `Fin.npow`, i.e. core
-- `Nat.powMod` (`@[semireducible]`, documented to reduce under `decide`);
-- master precedent `(2 : ZMod 11) ^ 2 * 3 = 1` by `decide` (`V/NegativeTwoSeed`).
-- FIXED: `norm_num` alternative evaluates the powers without `Nat.powMod`.
theorem q2rz_hW : q2rzW * seedVandermonde (vSeedPrime 2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide
      | decide +kernel
      | (norm_num [q2rzW, seedVandermonde, Matrix.mul_apply, Matrix.one_apply,
          Fin.sum_univ_succ] <;> decide)

-- VERIFIED: `vSeedResidueRow` is a literal match on `(q, ⟨k, _⟩)`
-- (`B3/ActualFrobeniusProducer.lean:57`); master decides it in
-- `vSeedResidueRow_lt_prime`.
theorem q2rz_hrow : Matrix.mulVec q2rzW ![7 * q2rzDinv, 8 * q2rzDinv, 5 * q2rzDinv, 8 * q2rzDinv, 9 * q2rzDinv] =
    fun i => (vSeedResidueRow 2 i : ZMod (vSeedPrime 2)) := by
  funext i
  fin_cases i <;> first | decide | decide +kernel
  -- values: W * e = [4, 2, 7, 3, 9], e = [4, 3, 6, 3, 2].

theorem q2_row_residue_zmod : ∀ i : Fin 5,
    vSeedCoeffResidue 2 i.val = (vSeedResidueRow 2 i : ZMod (vSeedPrime 2)) :=
  vSeedRowResidue_of_zmod (q := 2) (by first | norm_num [vSeedPrime] | decide)
    ((∏ r, q2rzD r : ℕ) : ZMod (vSeedPrime 2)) q2rzDinv q2rz_hDinv
    7 8 5 8 9
    q2rz_point0 q2rz_point1 q2rz_point2 q2rz_point3 q2rz_point4 q2rzW q2rz_hW q2rz_hrow

end
end Li2Lean.B3

#print axioms Li2Lean.B3.q2_row_residue_zmod

end
