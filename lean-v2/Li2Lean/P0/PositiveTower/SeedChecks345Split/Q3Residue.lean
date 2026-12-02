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

public import Li2Lean.P0.PositiveTower.SeedChecks345Split.Core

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

/-- q = 3 source seed residue; the integer table gives the target `12`. -/
theorem tower_q3_seed_residue :
    ratResidue 17 (p0SourceEvalQ (family (3 : ℤ) q3InRange) 4 0) =
      (12 : ZMod 17) := by
  let A : Matrix (Fin 8) (Fin 8) ℚ :=
    fun i j => (getInt num3 i.val j.val : ℚ) /
      (getNat den3 i.val j.val : ℚ)
  let L : Matrix (Fin 8) (Fin 8) ℚ := !![
    1, 0, 0, 0, 0, 0, 0, 0;
    53/16, 1, 0, 0, 0, 0, 0, 0;
    269/24, 1486/645, 1, 0, 0, 0, 0, 0;
    607/16, 1253/215, 7911/314, 1, 0, 0, 0, 0;
    13/32, -211/1290, 4141/3768, 839197/17418456, 1, 0, 0, 0;
    43/32, 523/1290, 17033/15072, 1794475/34836912,
      1335355943/981567658, 1, 0, 0;
    1309/288, 241/258, 575/1413, -552283/104510736,
      1663618622/1472351487, 22663184360692/6260282896629, 1, 0;
    1969/128, 12193/5160, 615943/60288, 56508239/139347648,
      -5164830337/1963135316, 44353603018523/4173521931086,
      252821235298931745/40446539269562588, 1]
  let U : Matrix (Fin 8) (Fin 8) ℚ := !![
    -8, -15/2, -45, -261/2, -402, -2547/2, -20403/5, -26241/2;
    0, -645/32, 1881/16, 6921/32, 6009/8, 81135/32,
      674199/80, 4436169/160;
    0, 0, 3768/215, 181224/215, 393504/215, 258684/43,
      21077352/1075, 68333496/1075;
    0, 0, 0, -2903076/157, -5602380/157, -19141038/157,
      -62467992/157, -1013564364/785;
    0, 0, 0, 0, -490783829/2903076, -6230094287/19353840,
      -6027142637/6048075, -15783138901/5080383;
    0, 0, 0, 0, 0, -6260282896629/78525412640,
      -14910466372041/49078382900, -187526993912969/171774340150;
    0, 0, 0, 0, 0, 0, 10111634817390647/104338048277150,
      2427522019301651389/4382198027640300;
    0, 0, 0, 0, 0, 0, 0,
      -152226465442226939391/4044653926956258800]
  have hEntries :
      (fun i j : Fin 8 =>
        (p0MatrixQ (3 : ℚ) 4 i j).eval (0 : ℚ)) = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, getInt, getNat, num3, den3,
        p0MatrixQ, p0CQ, p0BQ, p0AQ, p0UQ,
        p0TQ, p0BQQ, p0Q, Nat.choose,
        Finset.sum_range_succ]
  have hEvalDet :
      (Matrix.det (p0MatrixQ (3 : ℚ) 4)).eval (0 : ℚ) =
        Matrix.det (fun i j : Fin 8 =>
          (p0MatrixQ (3 : ℚ) 4 i j).eval (0 : ℚ)) := by
    have h := RingHom.map_det (Polynomial.evalRingHom (0 : ℚ))
      (p0MatrixQ (3 : ℚ) 4)
    change (Matrix.det (p0MatrixQ (3 : ℚ) 4)).eval (0 : ℚ) =
      Matrix.det (fun i j : Fin 8 =>
        (p0MatrixQ (3 : ℚ) 4 i j).eval (0 : ℚ)) at h
    exact h
  have hSource :
      p0SourceEvalQ (family (3 : ℤ) q3InRange) 4 0 =
        A.det := by
    change (p0CanonicalPolynomial (3 : ℤ) 4).eval (0 : ℚ) =
      A.det
    simp only [p0CanonicalPolynomial,
      if_pos (by decide : 4 ∣ (4 : ℕ))]
    norm_num only [Int.cast_ofNat]
    rw [hEvalDet, hEntries]
  have hLU : L * U = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L, U, A, getInt, getNat,
        num3, den3, Matrix.mul_apply, Fin.sum_univ_succ, List.getD]
  have hL : L.IsLowerTriangular := by
    dsimp [L]
    decide
  have hU : U.IsUpperTriangular := by
    dsimp [U]
    decide
  have hDet :
      A.det = (4110114566940127363557 / 1600000 : ℚ) := by
    rw [← hLU, Matrix.det_mul,
      Matrix.det_of_isLowerTriangular L hL,
      Matrix.det_of_isUpperTriangular hU]
    norm_num [L, U, Fin.prod_univ_succ]
  rw [hSource, hDet]
  norm_num [ratResidue]
  change ((4110114566940127363557 : Nat) : ZMod 17) *
    ((1600000 : Nat) : ZMod 17)⁻¹ = 12
  rw [← ZMod.natCast_mod 4110114566940127363557 17,
    ← ZMod.natCast_mod 1600000 17]
  norm_num
  change ((13 : Int) : ZMod 17) * (Nat.gcdA 11 17 : ZMod 17) = 12
  norm_num [Nat.gcdA, Nat.xgcd, Nat.xgcdAux, Nat.strongRec_eq]
  change ((-39 : Int) : ZMod 17) = ((12 : Int) : ZMod 17)
  rw [ZMod.intCast_eq_intCast_iff']
  norm_num


end

end Li2Lean.P0.PositiveTower.SeedChecks345

end
