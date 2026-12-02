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

public import Li2Lean.P0.PositiveTower.SeedChecks345Split.Q3Residue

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

/-- q = 4 source seed residue; the integer table gives the target `51`. -/
theorem tower_q4_seed_residue :
    ratResidue 53 (p0SourceEvalQ (family (4 : ℤ) q4InRange) 4 0) =
      (51 : ZMod 53) := by
  let A : Matrix (Fin 8) (Fin 8) ℚ :=
    fun i j => (getInt num4 i.val j.val : ℚ) /
      (getNat den4 i.val j.val : ℚ)
  let L : Matrix (Fin 8) (Fin 8) ℚ := !![
    1, 0, 0, 0, 0, 0, 0, 0;
    95/22, 1, 0, 0, 0, 0, 0, 0;
    213/11, 1324/449, 1, 0, 0, 0, 0, 0;
    349/4, 8877/898, 30244/2221, 1, 0, 0, 0, 0;
    19/66, -106/1347, 21689/159912, 3526301/267422808, 1, 0, 0, 0;
    41/33, 775/2694, 15391/106608, 26146763/1604536848,
      98728867617/57533454482, 1, 0, 0;
    1103/198, 3428/4041, 414131/1439208, -41045087/7220415816,
      55435808363/28766727241, 2913460562242014/759687672221677, 1, 0;
    13253/528, 10215/3592, 7517479/1918944, 2769629465/9627221088,
      -549664170303/115066908964, 18409139720502957/1519375344443354,
      305519945383442686725/40919349011183253268, 1]
  let U : Matrix (Fin 8) (Fin 8) ℚ := !![
    -11, -10, -84, -314, -1276, -5373, -114676/5, -98302;
    0, -449/11, 3374/11, 8931/11, 3638, 353443/22,
      774294/11, 16859717/55;
    0, 0, 79956/449, 1525722/449, 4840380/449, 20759517/449,
      445694292/2245, 1913345622/2245;
    0, 0, 0, -66855702/2221, -161775324/2221, -749095299/2221,
      -16141833576/11105, -13890857490/2221;
    0, 0, 0, 0, -28766727241/133711404, -124384486487/222852340,
      -617200833974/278565425, -3502515923024/389991595;
    0, 0, 0, 0, 0, -759687672221677/3452007268920,
      -840454541379818/719168181025, -28672266507680597/5034177267175;
    0, 0, 0, 0, 0, 0,
      81838698022366506536/170929726249877325,
      4252672944498885665552/1196508083749141275;
    0, 0, 0, 0, 0, 0, 0,
      -2332265731274392109118484/5370664557717801991425]
  have hEntries :
      (fun i j : Fin 8 =>
        (p0MatrixQ (4 : ℚ) 4 i j).eval (0 : ℚ)) = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, getInt, getNat, num4, den4,
        p0MatrixQ, p0CQ, p0BQ, p0AQ, p0UQ,
        p0TQ, p0BQQ, p0Q, Nat.choose,
        Finset.sum_range_succ]
  have hEvalDet :
      (Matrix.det (p0MatrixQ (4 : ℚ) 4)).eval (0 : ℚ) =
        Matrix.det (fun i j : Fin 8 =>
          (p0MatrixQ (4 : ℚ) 4 i j).eval (0 : ℚ)) := by
    have h := RingHom.map_det (Polynomial.evalRingHom (0 : ℚ))
      (p0MatrixQ (4 : ℚ) 4)
    change (Matrix.det (p0MatrixQ (4 : ℚ) 4)).eval (0 : ℚ) =
      Matrix.det (fun i j : Fin 8 =>
        (p0MatrixQ (4 : ℚ) 4 i j).eval (0 : ℚ)) at h
    exact h
  have hSource :
      p0SourceEvalQ (family (4 : ℤ) q4InRange) 4 0 =
        A.det := by
    change (p0CanonicalPolynomial (4 : ℤ) 4).eval (0 : ℚ) =
      A.det
    simp only [p0CanonicalPolynomial,
      if_pos (by decide : 4 ∣ (4 : ℕ))]
    norm_num only [Int.cast_ofNat]
    rw [hEvalDet, hEntries]
  have hLU : L * U = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L, U, A, getInt, getNat,
        num4, den4, Matrix.mul_apply, Fin.sum_univ_succ, List.getD]
  have hL : L.IsLowerTriangular := by
    dsimp [L]
    decide
  have hU : U.IsUpperTriangular := by
    dsimp [U]
    decide
  have hDet :
      A.det = (4664531462548784218236968 / 196875 : ℚ) := by
    rw [← hLU, Matrix.det_mul,
      Matrix.det_of_isLowerTriangular L hL,
      Matrix.det_of_isUpperTriangular hU]
    norm_num [L, U, Fin.prod_univ_succ]
  rw [hSource, hDet]
  norm_num [ratResidue]
  change ((4664531462548784218236968 : Nat) : ZMod 53) *
    ((196875 : Nat) : ZMod 53)⁻¹ = 51
  rw [← ZMod.natCast_mod 4664531462548784218236968 53,
    ← ZMod.natCast_mod 196875 53]
  norm_num
  change ((40 : Int) : ZMod 53) * (Nat.gcdA 33 53 : ZMod 53) = 51
  norm_num [Nat.gcdA, Nat.xgcd, Nat.xgcdAux, Nat.strongRec_eq]
  change ((-320 : Int) : ZMod 53) = ((51 : Int) : ZMod 53)
  rw [ZMod.intCast_eq_intCast_iff']
  norm_num


end

end Li2Lean.P0.PositiveTower.SeedChecks345

end
