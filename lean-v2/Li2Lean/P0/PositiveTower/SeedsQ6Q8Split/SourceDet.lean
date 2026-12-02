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

public import Li2Lean.P0.PositiveTower.SeedsQ6Q8Split.Q8Residue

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

private theorem source_det_bridge_at (q : Nat) (hq : InRange (q : Int)) :
    (seedMatrix q).det =
      p0SourceEvalQ (family (q : Int) hq) 4 0 := by
  unfold seedMatrix p0SourceEvalQ
  change Matrix.det ((Polynomial.evalRingHom (0 : Rat)).mapMatrix
      (p0MatrixQ (q : Rat) 4)) =
    (p0CanonicalPolynomial (q : Int) 4).eval 0
  have hdet :
      Matrix.det ((Polynomial.evalRingHom (0 : Rat)).mapMatrix
        (p0MatrixQ (q : Rat) 4)) =
        ((p0MatrixQ (q : Rat) 4).det).eval 0 := by
    exact (RingHom.map_det
      (Polynomial.evalRingHom (0 : Rat)) (p0MatrixQ (q : Rat) 4)).symm
  rw [hdet]
  simp [p0CanonicalPolynomial]

theorem tower_q6_source_det_bridge :
    (seedMatrix 6).det =
      p0SourceEvalQ (family (6 : Int) (by norm_num [InRange])) 4 0 := by
  exact source_det_bridge_at 6 (by norm_num [InRange])

theorem tower_q7_source_det_bridge :
    (seedMatrix 7).det =
      p0SourceEvalQ (family (7 : Int) (by norm_num [InRange])) 4 0 := by
  exact source_det_bridge_at 7 (by norm_num [InRange])

theorem tower_q8_source_det_bridge :
    (seedMatrix 8).det =
      p0SourceEvalQ (family (8 : Int) (by norm_num [InRange])) 4 0 := by
  exact source_det_bridge_at 8 (by norm_num [InRange])

end

end Li2Lean.P0.PositiveTower.Q6Q8

end
