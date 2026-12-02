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

public import Li2Lean.B3.H3RowResQ7ZModSplit.Point4

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 4. Inverse Vandermonde modulo 17 and the residue row -/

def q7rzW : Matrix (Fin 5) (Fin 5) (ZMod (vSeedPrime 7)) := !![
  1, 0, 0, 0, 0;
  5, 4, 14, 7, 4;
  5, 7, 9, 9, 4;
  1, 10, 15, 4, 4;
  5, 14, 13, 14, 5]

-- VERIFIED: the entries `((t : ℕ) : ZMod p) ^ j` use `Fin.npow`, i.e. core
-- `Nat.powMod` (`@[semireducible]`, documented to reduce under `decide`);
-- master precedent `(2 : ZMod 11) ^ 2 * 3 = 1` by `decide` (`V/NegativeTwoSeed`).
-- FIXED: `norm_num` alternative evaluates the powers without `Nat.powMod`.
theorem q7rz_hW : q7rzW * seedVandermonde (vSeedPrime 7) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide
      | decide +kernel
      | (norm_num [q7rzW, seedVandermonde, Matrix.mul_apply, Matrix.one_apply,
          Fin.sum_univ_succ] <;> decide)

-- VERIFIED: `vSeedResidueRow` is a literal match on `(q, ⟨k, _⟩)`
-- (`B3/ActualFrobeniusProducer.lean:57`); master decides it in
-- `vSeedResidueRow_lt_prime`.
theorem q7rz_hrow : Matrix.mulVec q7rzW ![9 * q7rzDinv, 14 * q7rzDinv, 7 * q7rzDinv, 1 * q7rzDinv, 8 * q7rzDinv] =
    fun i => (vSeedResidueRow 7 i : ZMod (vSeedPrime 7)) := by
  funext i
  fin_cases i <;> first | decide | decide +kernel
  -- values: W * e = [8, 0, 8, 16, 5], e = [8, 3, 10, 16, 9].

theorem q7_row_residue_zmod : ∀ i : Fin 5,
    vSeedCoeffResidue 7 i.val = (vSeedResidueRow 7 i : ZMod (vSeedPrime 7)) :=
  vSeedRowResidue_of_zmod (q := 7) (by first | norm_num [vSeedPrime] | decide)
    ((∏ r, q7rzD r : ℕ) : ZMod (vSeedPrime 7)) q7rzDinv q7rz_hDinv
    9 14 7 1 8
    q7rz_point0 q7rz_point1 q7rz_point2 q7rz_point3 q7rz_point4 q7rzW q7rz_hW q7rz_hrow

end
end Li2Lean.B3

#print axioms Li2Lean.B3.q7_row_residue_zmod

end
