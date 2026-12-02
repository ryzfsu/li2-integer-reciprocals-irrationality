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

public import Li2Lean.P0.PositiveTower.SeedChecks345Split.Q4Residue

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

/-- q = 5 source seed residue; the integer table gives the target `4`. -/
theorem tower_q5_seed_residue :
    ratResidue 11 (p0SourceEvalQ (family (5 : ℤ) q5InRange) 4 0) =
      (4 : ZMod 11) := by
  let A : Matrix (Fin 8) (Fin 8) ℚ :=
    fun i j => (getInt num5 i.val j.val : ℚ) /
      (getNat den5 i.val j.val : ℚ)
  let L : Matrix (Fin 8) (Fin 8) ℚ := !![
    1, 0, 0, 0, 0, 0, 0, 0;
    149/28, 1, 0, 0, 0, 0, 0, 0;
    1249/42, 8258/2301, 1, 0, 0, 0, 0, 0;
    4687/28, 11509/767, 490047/37417, 1, 0, 0, 0, 0;
    25/112, -709/15340, 987/22010, 77534569/15254478600, 1, 0, 0, 0;
    19/16, 3423/15340, 291387/5986720, 435103703/61017914400,
      169335309998/80503602521, 1, 0, 0;
    6689/1008, 110563/138060, 1001971/4490040, -355182247/91526871600,
      732854875996/241510807563, 769945250974113/194318922019247, 1, 0;
    8367/224, 308179/92040, 69984749/23946880, 18154414527/81357219200,
      -4828016950783/644028820168, 39701080595429883/3109102752307952,
      1832604033062947457133/214533764774400520360, 1]
  let U : Matrix (Fin 8) (Fin 8) ℚ := !![
    -14, -25/2, -135, -1235/2, -3120, -32805/2, -87497, -937495/2;
    0, -3835/56, 17665/28, 122415/56, 167865/14, 3665745/56,
      9975603/28, 108188435/56;
    0, 0, 1496680/2301, 22907740/2301, 31927120/767, 169249940/767,
      2710494376/2301, 4834683580/767;
    0, 0, 0, -2542413100/37417, -7717674700/37417,
      -44258819100/37417, -237272502760/37417, -1272669931540/37417;
    0, 0, 0, 0, -80503602521/305089572, -1742157550429/2033930480,
      -104742549507/25424131, -54613657028471/2669533755;
    0, 0, 0, 0, 0, -971594610096235/1932086460504,
      -1386471587865236/402518012605, -71671020012856483/3381151305882;
    0, 0, 0, 0, 0, 0, 5363344119360013009/3497740596346446,
      687242243051512553771/48968368348850244;
    0, 0, 0, 0, 0, 0, 0,
      -830977823146495400190403/321800647161600780540]
  have hEntries :
      (fun i j : Fin 8 =>
        (p0MatrixQ (5 : ℚ) 4 i j).eval (0 : ℚ)) = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, getInt, getNat, num5, den5,
        p0MatrixQ, p0CQ, p0BQ, p0AQ, p0UQ,
        p0TQ, p0BQQ, p0Q, Nat.choose,
        Finset.sum_range_succ]
  have hEvalDet :
      (Matrix.det (p0MatrixQ (5 : ℚ) 4)).eval (0 : ℚ) =
        Matrix.det (fun i j : Fin 8 =>
          (p0MatrixQ (5 : ℚ) 4 i j).eval (0 : ℚ)) := by
    have h := RingHom.map_det (Polynomial.evalRingHom (0 : ℚ))
      (p0MatrixQ (5 : ℚ) 4)
    change (Matrix.det (p0MatrixQ (5 : ℚ) 4)).eval (0 : ℚ) =
      Matrix.det (fun i j : Fin 8 =>
        (p0MatrixQ (5 : ℚ) 4 i j).eval (0 : ℚ)) at h
    exact h
  have hSource :
      p0SourceEvalQ (family (5 : ℤ) q5InRange) 4 0 =
        A.det := by
    change (p0CanonicalPolynomial (5 : ℤ) 4).eval (0 : ℚ) =
      A.det
    simp only [p0CanonicalPolynomial,
      if_pos (by decide : 4 ∣ (4 : ℕ))]
    norm_num only [Int.cast_ofNat]
    rw [hEvalDet, hEntries]
  have hLU : L * U = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L, U, A, getInt, getNat,
        num5, den5, Matrix.mul_apply, Fin.sum_univ_succ, List.getD]
  have hL : L.IsLowerTriangular := by
    dsimp [L]
    decide
  have hU : U.IsUpperTriangular := by
    dsimp [U]
    decide
  have hDet :
      A.det = (519361139466559625119001875 / 23328 : ℚ) := by
    rw [← hLU, Matrix.det_mul,
      Matrix.det_of_isLowerTriangular L hL,
      Matrix.det_of_isUpperTriangular hU]
    norm_num [L, U, Fin.prod_univ_succ]
  rw [hSource, hDet]
  norm_num [ratResidue]
  change ((519361139466559625119001875 : Nat) : ZMod 11) *
    ((23328 : Nat) : ZMod 11)⁻¹ = 4
  rw [← ZMod.natCast_mod 519361139466559625119001875 11,
    ← ZMod.natCast_mod 23328 11]
  norm_num
  change ((10 : Int) : ZMod 11) * (Nat.gcdA 8 11 : ZMod 11) = 4
  norm_num [Nat.gcdA, Nat.xgcd, Nat.xgcdAux, Nat.strongRec_eq]
  change ((-40 : Int) : ZMod 11) = ((4 : Int) : ZMod 11)
  rw [ZMod.intCast_eq_intCast_iff']
  norm_num


end

end Li2Lean.P0.PositiveTower.SeedChecks345

end
