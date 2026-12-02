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

public import Li2Lean.B3.H3RowResQ4ZModSplit.Point4

@[expose] public section

namespace Li2Lean.B3

noncomputable section

open Li2Lean
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-! ## 4. Inverse Vandermonde modulo 23 and the residue row -/

def q4rzW : Matrix (Fin 5) (Fin 5) (ZMod (vSeedPrime 4)) := !![
  1, 0, 0, 0, 0;
  19, 4, 20, 9, 17;
  12, 11, 22, 13, 11;
  13, 13, 21, 5, 17;
  1, 19, 6, 19, 1]

-- VERIFIED: the entries `((t : ℕ) : ZMod p) ^ j` use `Fin.npow`, i.e. core
-- `Nat.powMod` (`@[semireducible]`, documented to reduce under `decide`);
-- master precedent `(2 : ZMod 11) ^ 2 * 3 = 1` by `decide` (`V/NegativeTwoSeed`).
-- FIXED: `norm_num` alternative evaluates the powers without `Nat.powMod`.
theorem q4rz_hW : q4rzW * seedVandermonde (vSeedPrime 4) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | decide
      | decide +kernel
      | (norm_num [q4rzW, seedVandermonde, Matrix.mul_apply, Matrix.one_apply,
          Fin.sum_univ_succ] <;> decide)

-- VERIFIED: `vSeedResidueRow` is a literal match on `(q, ⟨k, _⟩)`
-- (`B3/ActualFrobeniusProducer.lean:57`); master decides it in
-- `vSeedResidueRow_lt_prime`.
theorem q4rz_hrow : Matrix.mulVec q4rzW ![5 * q4rzDinv, 1 * q4rzDinv, 21 * q4rzDinv, 14 * q4rzDinv, 18 * q4rzDinv] =
    fun i => (vSeedResidueRow 4 i : ZMod (vSeedPrime 4)) := by
  funext i
  fin_cases i <;> first | decide | decide +kernel
  -- values: W * e = [5, 8, 16, 21, 20], e = [5, 1, 21, 14, 18].

theorem q4_row_residue_zmod : ∀ i : Fin 5,
    vSeedCoeffResidue 4 i.val = (vSeedResidueRow 4 i : ZMod (vSeedPrime 4)) :=
  vSeedRowResidue_of_zmod (q := 4) (by first | norm_num [vSeedPrime] | decide)
    ((∏ r, q4rzD r : ℕ) : ZMod (vSeedPrime 4)) q4rzDinv q4rz_hDinv
    5 1 21 14 18
    q4rz_point0 q4rz_point1 q4rz_point2 q4rz_point3 q4rz_point4 q4rzW q4rz_hW q4rz_hrow

end
end Li2Lean.B3

#print axioms Li2Lean.B3.q4_row_residue_zmod

end
