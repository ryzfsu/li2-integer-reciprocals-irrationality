/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G032.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
private theorem root158_natMulPowRatCast (m k : Nat) :
    (((m * 2 ^ k : Nat) : Int) : Rat) = (m : Rat) * (2 : Rat) ^ k := by
  norm_num [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G032082P00U : Rat := ((-1877676961759033597569 : Rat) / 5969507650572297845000)
def q11EdgeS005G032082P00LogArgument : Rat := ((9576845786793872744929545817856538642709761 : Rat) / 35635021590241195227939553323391644025000000)
def q11EdgeS005G032082P00AtanArgument : Rat := ((-208630773528781510841 : Rat) / 273323735470000000000)
theorem q11EdgeS005G032082P00U_exact : q11EdgeS005G032082X - pinnedEdge 0 = q11EdgeS005G032082P00U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 32 - (8 : Int) * 5969507650572297845000) * (5969507650572297845000 : Int) = (-1877676961759033597569 : Int) * 5969507650572297845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X - pinnedEdge 0) = N3.frac (-1877676961759033597569) (5969507650572297845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082P00U = N3.frac (-1877676961759033597569) (5969507650572297845000) := by simp only [q11EdgeS005G032082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1877676961759033597569 : Int) * 5969507650572297845000 = (-1877676961759033597569 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X - pinnedEdge 0) = q11EdgeS005G032082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082P00LogArgument_exact : q11EdgeS005G032082P00U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082P00LogArgument := by
  have hBridge1 : q11EdgeS005G032082P00U = N3.frac (-1877676961759033597569) (5969507650572297845000) := by simp only [q11EdgeS005G032082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1877676961759033597569 : Int) * (-1877676961759033597569 : Int) * (35635021590241195227939553323391644025000000 : Int) = (3525670772720635319136645817856538642709761 : Int) * 5969507650572297845000 * 5969507650572297845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P00U * q11EdgeS005G032082P00U) = N3.frac (3525670772720635319136645817856538642709761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00U ^ 2) = (q11EdgeS005G032082P00U * q11EdgeS005G032082P00U) := pow_two q11EdgeS005G032082P00U
  have hBridge8 : (q11EdgeS005G032082P00U ^ 2) = N3.frac (3525670772720635319136645817856538642709761) (35635021590241195227939553323391644025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2148396174000000 : Int) * (2148396174000000 : Int) * (27181038950623516125123131384521 : Int) = (4615606120457838276000000000000 : Int) * 5213543799626461 * 5213543799626461 := by decide +kernel
  have hBridge14 : (q11EdgeS005G032082Y * q11EdgeS005G032082Y) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G032082Y ^ 2) = (q11EdgeS005G032082Y * q11EdgeS005G032082Y) := pow_two q11EdgeS005G032082Y
  have hBridge16 : (q11EdgeS005G032082Y ^ 2) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := hBridge15.trans hBridge14
  have hInt17 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3525670772720635319136645817856538642709761 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 35635021590241195227939553323391644025000000) * (35635021590241195227939553323391644025000000 : Int) = (9576845786793872744929545817856538642709761 : Int) * 35635021590241195227939553323391644025000000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082P00U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (9576845786793872744929545817856538642709761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082P00LogArgument = N3.frac (9576845786793872744929545817856538642709761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9576845786793872744929545817856538642709761 : Int) * 35635021590241195227939553323391644025000000 = (9576845786793872744929545817856538642709761 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082P00U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082P00AtanArgument_exact : q11EdgeS005G032082P00U / q11EdgeS005G032082Y = q11EdgeS005G032082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G032082P00U = N3.frac (-1877676961759033597569) (5969507650572297845000) := by simp only [q11EdgeS005G032082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273323735470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1877676961759033597569 : Int) * 5213543799626461 * (273323735470000000000 : Int) = (-208630773528781510841 : Int) * 5969507650572297845000 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P00U / q11EdgeS005G032082Y) = N3.frac (-208630773528781510841) (273323735470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082P00AtanArgument = N3.frac (-208630773528781510841) (273323735470000000000) := by simp only [q11EdgeS005G032082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (273323735470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (273323735470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-208630773528781510841 : Int) * 273323735470000000000 = (-208630773528781510841 : Int) * 273323735470000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P00U / q11EdgeS005G032082Y) = q11EdgeS005G032082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082P00LogK : Int := -2
def q11EdgeS005G032082P00LogDown : Rat := ((295491705353 : Rat) / 274877906944)
def q11EdgeS005G032082P00LogUp : Rat := ((1181966821413 : Rat) / 1099511627776)
def q11EdgeS005G032082P00LogY : Rat := ((20613798409 : Rat) / 570369612297)
theorem q11EdgeS005G032082P00LogK_exact : logRed q11EdgeS005G032082P00LogArgument = q11EdgeS005G032082P00LogK := by
  have hBridge1 : q11EdgeS005G032082P00LogArgument = N3.frac (9576845786793872744929545817856538642709761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35635021590241195227939553323391644025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1506193755668258471281408521300845193531841 : Int) * 9576845786793872744929545817856538642709761 + (-404786770972997978990883872670022714708091 : Int) * 35635021590241195227939553323391644025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082P00LogArgument.num = (9576845786793872744929545817856538642709761 : Int) ∧ q11EdgeS005G032082P00LogArgument.den = (35635021590241195227939553323391644025000000 : Nat) := N3.canonical hInt2 (1506193755668258471281408521300845193531841) (-404786770972997978990883872670022714708091) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9576845786793872744929545817856538642709761 := by decide +kernel
  have hInt6 : (9576845786793872744929545817856538642709761 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 9576845786793872744929545817856538642709761 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35635021590241195227939553323391644025000000 := by decide +kernel
  have hInt9 : (35635021590241195227939553323391644025000000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 35635021590241195227939553323391644025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9576845786793872744929545817856538642709761 : Int) * 4 * (8908755397560298806984888330847911006250000 : Int) = (9576845786793872744929545817856538642709761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G032082P00LogArgument / pow2z (-2 : Int)) = N3.frac (9576845786793872744929545817856538642709761) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (8908755397560298806984888330847911006250000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (9576845786793872744929545817856538642709761 : Int) * 3 ≤ (4 : Int) * 8908755397560298806984888330847911006250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082P00LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (8908755397560298806984888330847911006250000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 8908755397560298806984888330847911006250000 ≤ (9576845786793872744929545817856538642709761 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082P00LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (142 : Int) - 144 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082P00LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9576845786793872744929545817856538642709761 : Int) - (Nat.log2 35635021590241195227939553323391644025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G032082P00LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G032082P00LogDown_exact : rdn (q11EdgeS005G032082P00LogArgument / pow2z q11EdgeS005G032082P00LogK) = q11EdgeS005G032082P00LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G032082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G032082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G032082P00LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G032082P00LogArgument = N3.frac (9576845786793872744929545817856538642709761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9576845786793872744929545817856538642709761 : Int) * 4 * (8908755397560298806984888330847911006250000 : Int) = (9576845786793872744929545817856538642709761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P00LogArgument / pow2z q11EdgeS005G032082P00LogK) = N3.frac (9576845786793872744929545817856538642709761) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (8908755397560298806984888330847911006250000 : Nat) := by decide +kernel
  have hInt18 : (1181966821412 : Int) * 8908755397560298806984888330847911006250000 ≤ (9576845786793872744929545817856538642709761 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (9576845786793872744929545817856538642709761 : Int) * 1099511627776 < ((1181966821412 : Int)+1) * 8908755397560298806984888330847911006250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G032082P00LogArgument / pow2z q11EdgeS005G032082P00LogK)) = N3.frac (1181966821412) 1099511627776 := root129_rdn_cert (1181966821412 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P00LogDown = N3.frac (295491705353) (274877906944) := by simp only [q11EdgeS005G032082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1181966821412 : Int) * 274877906944 = (295491705353 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G032082P00LogArgument / pow2z q11EdgeS005G032082P00LogK)) = q11EdgeS005G032082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G032082P00LogUp_exact : rup (q11EdgeS005G032082P00LogArgument / pow2z q11EdgeS005G032082P00LogK) = q11EdgeS005G032082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G032082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G032082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G032082P00LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G032082P00LogArgument = N3.frac (9576845786793872744929545817856538642709761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9576845786793872744929545817856538642709761 : Int) * 4 * (8908755397560298806984888330847911006250000 : Int) = (9576845786793872744929545817856538642709761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G032082P00LogArgument / pow2z q11EdgeS005G032082P00LogK) = N3.frac (9576845786793872744929545817856538642709761) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (8908755397560298806984888330847911006250000 : Nat) := by decide +kernel
  have hInt25 : ((1181966821413 : Int)-1) * 8908755397560298806984888330847911006250000 < (9576845786793872744929545817856538642709761 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (9576845786793872744929545817856538642709761 : Int) * 1099511627776 ≤ (1181966821413 : Int) * 8908755397560298806984888330847911006250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G032082P00LogArgument / pow2z q11EdgeS005G032082P00LogK)) = N3.frac (1181966821413) 1099511627776 := root129_rup_cert (1181966821413 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G032082P00LogUp = N3.frac (1181966821413) (1099511627776) := by simp only [q11EdgeS005G032082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1181966821413 : Int) * 1099511627776 = (1181966821413 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G032082P00LogArgument / pow2z q11EdgeS005G032082P00LogK)) = q11EdgeS005G032082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G032082P00LogY_exact : logCoordinate q11EdgeS005G032082P00LogDown = q11EdgeS005G032082P00LogY := by
  have hBridge1 : q11EdgeS005G032082P00LogDown = N3.frac (295491705353) (274877906944) := by simp only [q11EdgeS005G032082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((295491705353 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (20613798409 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082P00LogDown - (1 : Rat)) = N3.frac (20613798409) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((295491705353 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (570369612297 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P00LogDown + (1 : Rat)) = N3.frac (570369612297) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20613798409 : Int) * 274877906944 * (570369612297 : Int) = (20613798409 : Int) * 274877906944 * (570369612297 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082P00LogDown - (1 : Rat)) / (q11EdgeS005G032082P00LogDown + (1 : Rat))) = N3.frac (20613798409) (570369612297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082P00LogDown = ((q11EdgeS005G032082P00LogDown - (1 : Rat)) / (q11EdgeS005G032082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082P00LogDown = N3.frac (20613798409) (570369612297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20613798409 : Int) * 570369612297 = (20613798409 : Int) * 570369612297 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082P00LogDown = q11EdgeS005G032082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082P00LogH0 : Rat := ((467834737277488666389228470853718599472277161736282122370242663502177021662683832591295473616690631633945280456722286916 : Rat) / 467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955)
def q11EdgeS005G032082P00LogH1 : Rat := ((479523394943368199923527503032437619231484428270977305866415758081579043637600783963408050304281 : Rat) / 1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995)
def q11EdgeS005G032082P00LogH2 : Rat := ((884531209067252608939130432383540239663358339536675276833090399329749536 : Rat) / 4418529425504912396823743534394664482794632334345694082514990329135890555)
def q11EdgeS005G032082P00LogH3 : Rat := ((388452931374829593912472339594415030843405003485 : Rat) / 2716407921650188314728133215583358675987746646479)
def q11EdgeS005G032082P00LogH4 : Rat := ((132680029596805668450364 : Rat) / 1192845480316710343259433)
def q11EdgeS005G032082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P00LogP1 : Rat := ((424928684846890931281 : Rat) / 325321494631830093616209)
def q11EdgeS005G032082P00LogP2 : Rat := ((180564387205708354558763777893999464300961 : Rat) / 105834074869487856417979216191559428934587531681)
def q11EdgeS005G032082P00LogP3 : Rat := ((76726987585506430427286322518919081562851384888879974953261041 : Rat) / 34430099419518797897327871696581801164633498709187226616999924642617329)
def q11EdgeS005G032082P00LogP4 : Rat := ((32603497926972974925679601201742398862672204994653660273186308349799241460385523521 : Rat) / 11200851403480361032492707052091438807147367464756727002957770236544375034942331309584178685761)
def q11EdgeS005G032082P00LogP5 : Rat := ((13854161495516961061126326408429075279286703724427825811824116468712548889539764552202858847990420160401 : Rat) / 3643877719729262841592152479611395607366747607687594441028253435006046717057810542122165765692887491234547569547100049)
def q11EdgeS005G032082P00LogP6 : Rat := ((5887030623946457894439384298076502004585115003831786361781066041158526431480773144990983712410876353171463587292480288403681 : Rat) / 1185431746037948663928002705164247054031295115425036210714042790893528283406061183664755060087768893272045877076240875074170721123023531094241)
theorem q11EdgeS005G032082P00LogH6_exact : hsum (q11EdgeS005G032082P00LogY ^ 2) 6 0 = q11EdgeS005G032082P00LogH6 := by
  have hBridge1 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge8 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082P00LogH5_exact : hsum (q11EdgeS005G032082P00LogY ^ 2) 5 1 = q11EdgeS005G032082P00LogH5 := by
  have hBridge1 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge8 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (424928684846890931281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 325321494631830093616209 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH6)) = q11EdgeS005G032082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P00LogY ^ 2) 5 0 q11EdgeS005G032082P00LogH6 q11EdgeS005G032082P00LogH5 q11EdgeS005G032082P00LogH6_exact hBridge32
theorem q11EdgeS005G032082P00LogH4_exact : hsum (q11EdgeS005G032082P00LogY ^ 2) 4 2 = q11EdgeS005G032082P00LogH4 := by
  have hBridge1 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge8 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P00LogH4 = N3.frac (132680029596805668450364) (1192845480316710343259433) := by simp only [q11EdgeS005G032082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3578536440950131029778299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (424928684846890931281 : Int) * (1 : Int) * (3578536440950131029778299 : Int) = (424928684846890931281 : Int) * 325321494631830093616209 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH5) = N3.frac (424928684846890931281) (3578536440950131029778299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3578536440950131029778299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1192845480316710343259433 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3578536440950131029778299 + (424928684846890931281 : Int) * 9) * (1192845480316710343259433 : Int) = (132680029596805668450364 : Int) * 9 * 3578536440950131029778299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH5)) = N3.frac (132680029596805668450364) (1192845480316710343259433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1192845480316710343259433 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1192845480316710343259433 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (132680029596805668450364 : Int) * 1192845480316710343259433 = (132680029596805668450364 : Int) * 1192845480316710343259433 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH5)) = q11EdgeS005G032082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P00LogY ^ 2) 4 1 q11EdgeS005G032082P00LogH5 q11EdgeS005G032082P00LogH4 q11EdgeS005G032082P00LogH5_exact hBridge32
theorem q11EdgeS005G032082P00LogH3_exact : hsum (q11EdgeS005G032082P00LogY ^ 2) 3 3 = q11EdgeS005G032082P00LogH3 := by
  have hBridge1 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge8 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P00LogH3 = N3.frac (388452931374829593912472339594415030843405003485) (2716407921650188314728133215583358675987746646479) := by simp only [q11EdgeS005G032082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P00LogH4 = N3.frac (132680029596805668450364) (1192845480316710343259433) := by simp only [q11EdgeS005G032082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1192845480316710343259433 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (388058274521455473532590459369051239426820949497 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (424928684846890931281 : Int) * (132680029596805668450364 : Int) * (388058274521455473532590459369051239426820949497 : Int) = (56379550482017197125982889337684488083436284 : Int) * 325321494631830093616209 * 1192845480316710343259433 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH4) = N3.frac (56379550482017197125982889337684488083436284) (388058274521455473532590459369051239426820949497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (388058274521455473532590459369051239426820949497 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2716407921650188314728133215583358675987746646479 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 388058274521455473532590459369051239426820949497 + (56379550482017197125982889337684488083436284 : Int) * 7) * (2716407921650188314728133215583358675987746646479 : Int) = (388452931374829593912472339594415030843405003485 : Int) * 7 * 388058274521455473532590459369051239426820949497 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH4)) = N3.frac (388452931374829593912472339594415030843405003485) (2716407921650188314728133215583358675987746646479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2716407921650188314728133215583358675987746646479 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2716407921650188314728133215583358675987746646479 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (388452931374829593912472339594415030843405003485 : Int) * 2716407921650188314728133215583358675987746646479 = (388452931374829593912472339594415030843405003485 : Int) * 2716407921650188314728133215583358675987746646479 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH4)) = q11EdgeS005G032082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P00LogY ^ 2) 3 2 q11EdgeS005G032082P00LogH4 q11EdgeS005G032082P00LogH3 q11EdgeS005G032082P00LogH4_exact hBridge32
theorem q11EdgeS005G032082P00LogH2_exact : hsum (q11EdgeS005G032082P00LogY ^ 2) 2 4 = q11EdgeS005G032082P00LogH2 := by
  have hBridge1 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge8 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P00LogH2 = N3.frac (884531209067252608939130432383540239663358339536675276833090399329749536) (4418529425504912396823743534394664482794632334345694082514990329135890555) := by simp only [q11EdgeS005G032082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P00LogH3 = N3.frac (388452931374829593912472339594415030843405003485) (2716407921650188314728133215583358675987746646479) := by simp only [q11EdgeS005G032082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2716407921650188314728133215583358675987746646479 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (883705885100982479364748706878932896558926466869138816502998065827178111 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (424928684846890931281 : Int) * (388452931374829593912472339594415030843405003485 : Int) * (883705885100982479364748706878932896558926466869138816502998065827178111 : Int) = (165064793254025914876345100921468620886374533507292066018466700514285 : Int) * 325321494631830093616209 * 2716407921650188314728133215583358675987746646479 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH3) = N3.frac (165064793254025914876345100921468620886374533507292066018466700514285) (883705885100982479364748706878932896558926466869138816502998065827178111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (883705885100982479364748706878932896558926466869138816502998065827178111 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4418529425504912396823743534394664482794632334345694082514990329135890555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 883705885100982479364748706878932896558926466869138816502998065827178111 + (165064793254025914876345100921468620886374533507292066018466700514285 : Int) * 5) * (4418529425504912396823743534394664482794632334345694082514990329135890555 : Int) = (884531209067252608939130432383540239663358339536675276833090399329749536 : Int) * 5 * 883705885100982479364748706878932896558926466869138816502998065827178111 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH3)) = N3.frac (884531209067252608939130432383540239663358339536675276833090399329749536) (4418529425504912396823743534394664482794632334345694082514990329135890555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4418529425504912396823743534394664482794632334345694082514990329135890555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4418529425504912396823743534394664482794632334345694082514990329135890555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (884531209067252608939130432383540239663358339536675276833090399329749536 : Int) * 4418529425504912396823743534394664482794632334345694082514990329135890555 = (884531209067252608939130432383540239663358339536675276833090399329749536 : Int) * 4418529425504912396823743534394664482794632334345694082514990329135890555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH3)) = q11EdgeS005G032082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P00LogY ^ 2) 2 3 q11EdgeS005G032082P00LogH3 q11EdgeS005G032082P00LogH2 q11EdgeS005G032082P00LogH3_exact hBridge32
theorem q11EdgeS005G032082P00LogH1_exact : hsum (q11EdgeS005G032082P00LogY ^ 2) 1 5 = q11EdgeS005G032082P00LogH1 := by
  have hBridge1 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge8 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P00LogH1 = N3.frac (479523394943368199923527503032437619231484428270977305866415758081579043637600783963408050304281) (1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995) := by simp only [q11EdgeS005G032082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P00LogH2 = N3.frac (884531209067252608939130432383540239663358339536675276833090399329749536) (4418529425504912396823743534394664482794632334345694082514990329135890555) := by simp only [q11EdgeS005G032082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4418529425504912396823743534394664482794632334345694082514990329135890555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (424928684846890931281 : Int) * (884531209067252608939130432383540239663358339536675276833090399329749536 : Int) * (1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 : Int) = (375862683374977978006145804081625814624820056383984073222253518291889365067722386751517635616 : Int) * 325321494631830093616209 * 4418529425504912396823743534394664482794632334345694082514990329135890555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH2) = N3.frac (375862683374977978006145804081625814624820056383984073222253518291889365067722386751517635616) (1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 + (375862683374977978006145804081625814624820056383984073222253518291889365067722386751517635616 : Int) * 3) * (1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 : Int) = (479523394943368199923527503032437619231484428270977305866415758081579043637600783963408050304281 : Int) * 3 * 1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH2)) = N3.frac (479523394943368199923527503032437619231484428270977305866415758081579043637600783963408050304281) (1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (479523394943368199923527503032437619231484428270977305866415758081579043637600783963408050304281 : Int) * 1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 = (479523394943368199923527503032437619231484428270977305866415758081579043637600783963408050304281 : Int) * 1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH2)) = q11EdgeS005G032082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P00LogY ^ 2) 1 4 q11EdgeS005G032082P00LogH2 q11EdgeS005G032082P00LogH1 q11EdgeS005G032082P00LogH2_exact hBridge32
theorem q11EdgeS005G032082P00LogH0_exact : hsum (q11EdgeS005G032082P00LogY ^ 2) 0 6 = q11EdgeS005G032082P00LogH0 := by
  have hBridge1 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge8 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P00LogH0 = N3.frac (467834737277488666389228470853718599472277161736282122370242663502177021662683832591295473616690631633945280456722286916) (467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955) := by simp only [q11EdgeS005G032082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P00LogH1 = N3.frac (479523394943368199923527503032437619231484428270977305866415758081579043637600783963408050304281) (1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995) := by simp only [q11EdgeS005G032082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (424928684846890931281 : Int) * (479523394943368199923527503032437619231484428270977305866415758081579043637600783963408050304281 : Int) * (467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 : Int) = (203763245566601718235569303589496526877885416374169104950139343067692973598146352284200352770070258845009031511113961 : Int) * 325321494631830093616209 * 1437442596779979665836564071685067980250578824643779965379580513689861462817599184729969598005995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH1) = N3.frac (203763245566601718235569303589496526877885416374169104950139343067692973598146352284200352770070258845009031511113961) (467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 + (203763245566601718235569303589496526877885416374169104950139343067692973598146352284200352770070258845009031511113961 : Int) * 1) * (467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 : Int) = (467834737277488666389228470853718599472277161736282122370242663502177021662683832591295473616690631633945280456722286916 : Int) * 1 * 467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH1)) = N3.frac (467834737277488666389228470853718599472277161736282122370242663502177021662683832591295473616690631633945280456722286916) (467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (467834737277488666389228470853718599472277161736282122370242663502177021662683832591295473616690631633945280456722286916 : Int) * 467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 = (467834737277488666389228470853718599472277161736282122370242663502177021662683832591295473616690631633945280456722286916 : Int) * 467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P00LogY ^ 2) * q11EdgeS005G032082P00LogH1)) = q11EdgeS005G032082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P00LogY ^ 2) 0 5 q11EdgeS005G032082P00LogH1 q11EdgeS005G032082P00LogH0 q11EdgeS005G032082P00LogH1_exact hBridge32
theorem q11EdgeS005G032082P00LogP0_exact : (q11EdgeS005G032082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P00LogP0 := by
  have hBridge1 : q11EdgeS005G032082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082P00LogP1_exact : (q11EdgeS005G032082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P00LogP1 := by
  have hBridge1 : q11EdgeS005G032082P00LogP1 = N3.frac (424928684846890931281) (325321494631830093616209) := by simp only [q11EdgeS005G032082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge10 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (424928684846890931281 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 1 * 325321494631830093616209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P00LogP0 * (q11EdgeS005G032082P00LogY ^ 2)) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (424928684846890931281 : Int) * 325321494631830093616209 = (424928684846890931281 : Int) * 325321494631830093616209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P00LogP0 * (q11EdgeS005G032082P00LogY ^ 2)) = q11EdgeS005G032082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P00LogY ^ 2) 0 q11EdgeS005G032082P00LogP0 q11EdgeS005G032082P00LogP1 q11EdgeS005G032082P00LogP0_exact hBridge19
theorem q11EdgeS005G032082P00LogP2_exact : (q11EdgeS005G032082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P00LogP2 := by
  have hBridge1 : q11EdgeS005G032082P00LogP2 = N3.frac (180564387205708354558763777893999464300961) (105834074869487856417979216191559428934587531681) := by simp only [q11EdgeS005G032082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P00LogP1 = N3.frac (424928684846890931281) (325321494631830093616209) := by simp only [q11EdgeS005G032082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge10 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge9.trans hBridge8
  have hInt11 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (105834074869487856417979216191559428934587531681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (424928684846890931281 : Int) * (424928684846890931281 : Int) * (105834074869487856417979216191559428934587531681 : Int) = (180564387205708354558763777893999464300961 : Int) * 325321494631830093616209 * 325321494631830093616209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P00LogP1 * (q11EdgeS005G032082P00LogY ^ 2)) = N3.frac (180564387205708354558763777893999464300961) (105834074869487856417979216191559428934587531681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105834074869487856417979216191559428934587531681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (105834074869487856417979216191559428934587531681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (180564387205708354558763777893999464300961 : Int) * 105834074869487856417979216191559428934587531681 = (180564387205708354558763777893999464300961 : Int) * 105834074869487856417979216191559428934587531681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P00LogP1 * (q11EdgeS005G032082P00LogY ^ 2)) = q11EdgeS005G032082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P00LogY ^ 2) 1 q11EdgeS005G032082P00LogP1 q11EdgeS005G032082P00LogP2 q11EdgeS005G032082P00LogP1_exact hBridge19
theorem q11EdgeS005G032082P00LogP3_exact : (q11EdgeS005G032082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P00LogP3 := by
  have hBridge1 : q11EdgeS005G032082P00LogP3 = N3.frac (76726987585506430427286322518919081562851384888879974953261041) (34430099419518797897327871696581801164633498709187226616999924642617329) := by simp only [q11EdgeS005G032082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P00LogP2 = N3.frac (180564387205708354558763777893999464300961) (105834074869487856417979216191559428934587531681) := by simp only [q11EdgeS005G032082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge10 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge9.trans hBridge8
  have hInt11 : (105834074869487856417979216191559428934587531681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34430099419518797897327871696581801164633498709187226616999924642617329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (180564387205708354558763777893999464300961 : Int) * (424928684846890931281 : Int) * (34430099419518797897327871696581801164633498709187226616999924642617329 : Int) = (76726987585506430427286322518919081562851384888879974953261041 : Int) * 105834074869487856417979216191559428934587531681 * 325321494631830093616209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P00LogP2 * (q11EdgeS005G032082P00LogY ^ 2)) = N3.frac (76726987585506430427286322518919081562851384888879974953261041) (34430099419518797897327871696581801164633498709187226616999924642617329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34430099419518797897327871696581801164633498709187226616999924642617329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (34430099419518797897327871696581801164633498709187226616999924642617329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76726987585506430427286322518919081562851384888879974953261041 : Int) * 34430099419518797897327871696581801164633498709187226616999924642617329 = (76726987585506430427286322518919081562851384888879974953261041 : Int) * 34430099419518797897327871696581801164633498709187226616999924642617329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P00LogP2 * (q11EdgeS005G032082P00LogY ^ 2)) = q11EdgeS005G032082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P00LogY ^ 2) 2 q11EdgeS005G032082P00LogP2 q11EdgeS005G032082P00LogP3 q11EdgeS005G032082P00LogP2_exact hBridge19
theorem q11EdgeS005G032082P00LogP4_exact : (q11EdgeS005G032082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P00LogP4 := by
  have hBridge1 : q11EdgeS005G032082P00LogP4 = N3.frac (32603497926972974925679601201742398862672204994653660273186308349799241460385523521) (11200851403480361032492707052091438807147367464756727002957770236544375034942331309584178685761) := by simp only [q11EdgeS005G032082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P00LogP3 = N3.frac (76726987585506430427286322518919081562851384888879974953261041) (34430099419518797897327871696581801164633498709187226616999924642617329) := by simp only [q11EdgeS005G032082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge10 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge9.trans hBridge8
  have hInt11 : (34430099419518797897327871696581801164633498709187226616999924642617329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11200851403480361032492707052091438807147367464756727002957770236544375034942331309584178685761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (76726987585506430427286322518919081562851384888879974953261041 : Int) * (424928684846890931281 : Int) * (11200851403480361032492707052091438807147367464756727002957770236544375034942331309584178685761 : Int) = (32603497926972974925679601201742398862672204994653660273186308349799241460385523521 : Int) * 34430099419518797897327871696581801164633498709187226616999924642617329 * 325321494631830093616209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P00LogP3 * (q11EdgeS005G032082P00LogY ^ 2)) = N3.frac (32603497926972974925679601201742398862672204994653660273186308349799241460385523521) (11200851403480361032492707052091438807147367464756727002957770236544375034942331309584178685761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11200851403480361032492707052091438807147367464756727002957770236544375034942331309584178685761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11200851403480361032492707052091438807147367464756727002957770236544375034942331309584178685761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32603497926972974925679601201742398862672204994653660273186308349799241460385523521 : Int) * 11200851403480361032492707052091438807147367464756727002957770236544375034942331309584178685761 = (32603497926972974925679601201742398862672204994653660273186308349799241460385523521 : Int) * 11200851403480361032492707052091438807147367464756727002957770236544375034942331309584178685761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P00LogP3 * (q11EdgeS005G032082P00LogY ^ 2)) = q11EdgeS005G032082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P00LogY ^ 2) 3 q11EdgeS005G032082P00LogP3 q11EdgeS005G032082P00LogP4 q11EdgeS005G032082P00LogP3_exact hBridge19
theorem q11EdgeS005G032082P00LogP5_exact : (q11EdgeS005G032082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P00LogP5 := by
  have hBridge1 : q11EdgeS005G032082P00LogP5 = N3.frac (13854161495516961061126326408429075279286703724427825811824116468712548889539764552202858847990420160401) (3643877719729262841592152479611395607366747607687594441028253435006046717057810542122165765692887491234547569547100049) := by simp only [q11EdgeS005G032082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P00LogP4 = N3.frac (32603497926972974925679601201742398862672204994653660273186308349799241460385523521) (11200851403480361032492707052091438807147367464756727002957770236544375034942331309584178685761) := by simp only [q11EdgeS005G032082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge10 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge9.trans hBridge8
  have hInt11 : (11200851403480361032492707052091438807147367464756727002957770236544375034942331309584178685761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3643877719729262841592152479611395607366747607687594441028253435006046717057810542122165765692887491234547569547100049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32603497926972974925679601201742398862672204994653660273186308349799241460385523521 : Int) * (424928684846890931281 : Int) * (3643877719729262841592152479611395607366747607687594441028253435006046717057810542122165765692887491234547569547100049 : Int) = (13854161495516961061126326408429075279286703724427825811824116468712548889539764552202858847990420160401 : Int) * 11200851403480361032492707052091438807147367464756727002957770236544375034942331309584178685761 * 325321494631830093616209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P00LogP4 * (q11EdgeS005G032082P00LogY ^ 2)) = N3.frac (13854161495516961061126326408429075279286703724427825811824116468712548889539764552202858847990420160401) (3643877719729262841592152479611395607366747607687594441028253435006046717057810542122165765692887491234547569547100049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3643877719729262841592152479611395607366747607687594441028253435006046717057810542122165765692887491234547569547100049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3643877719729262841592152479611395607366747607687594441028253435006046717057810542122165765692887491234547569547100049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13854161495516961061126326408429075279286703724427825811824116468712548889539764552202858847990420160401 : Int) * 3643877719729262841592152479611395607366747607687594441028253435006046717057810542122165765692887491234547569547100049 = (13854161495516961061126326408429075279286703724427825811824116468712548889539764552202858847990420160401 : Int) * 3643877719729262841592152479611395607366747607687594441028253435006046717057810542122165765692887491234547569547100049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P00LogP4 * (q11EdgeS005G032082P00LogY ^ 2)) = q11EdgeS005G032082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P00LogY ^ 2) 4 q11EdgeS005G032082P00LogP4 q11EdgeS005G032082P00LogP5 q11EdgeS005G032082P00LogP4_exact hBridge19
theorem q11EdgeS005G032082P00LogP6_exact : (q11EdgeS005G032082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P00LogP6 := by
  have hBridge1 : q11EdgeS005G032082P00LogP6 = N3.frac (5887030623946457894439384298076502004585115003831786361781066041158526431480773144990983712410876353171463587292480288403681) (1185431746037948663928002705164247054031295115425036210714042790893528283406061183664755060087768893272045877076240875074170721123023531094241) := by simp only [q11EdgeS005G032082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P00LogP5 = N3.frac (13854161495516961061126326408429075279286703724427825811824116468712548889539764552202858847990420160401) (3643877719729262841592152479611395607366747607687594441028253435006046717057810542122165765692887491234547569547100049) := by simp only [q11EdgeS005G032082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge10 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge9.trans hBridge8
  have hInt11 : (3643877719729262841592152479611395607366747607687594441028253435006046717057810542122165765692887491234547569547100049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1185431746037948663928002705164247054031295115425036210714042790893528283406061183664755060087768893272045877076240875074170721123023531094241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13854161495516961061126326408429075279286703724427825811824116468712548889539764552202858847990420160401 : Int) * (424928684846890931281 : Int) * (1185431746037948663928002705164247054031295115425036210714042790893528283406061183664755060087768893272045877076240875074170721123023531094241 : Int) = (5887030623946457894439384298076502004585115003831786361781066041158526431480773144990983712410876353171463587292480288403681 : Int) * 3643877719729262841592152479611395607366747607687594441028253435006046717057810542122165765692887491234547569547100049 * 325321494631830093616209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P00LogP5 * (q11EdgeS005G032082P00LogY ^ 2)) = N3.frac (5887030623946457894439384298076502004585115003831786361781066041158526431480773144990983712410876353171463587292480288403681) (1185431746037948663928002705164247054031295115425036210714042790893528283406061183664755060087768893272045877076240875074170721123023531094241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1185431746037948663928002705164247054031295115425036210714042790893528283406061183664755060087768893272045877076240875074170721123023531094241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1185431746037948663928002705164247054031295115425036210714042790893528283406061183664755060087768893272045877076240875074170721123023531094241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5887030623946457894439384298076502004585115003831786361781066041158526431480773144990983712410876353171463587292480288403681 : Int) * 1185431746037948663928002705164247054031295115425036210714042790893528283406061183664755060087768893272045877076240875074170721123023531094241 = (5887030623946457894439384298076502004585115003831786361781066041158526431480773144990983712410876353171463587292480288403681 : Int) * 1185431746037948663928002705164247054031295115425036210714042790893528283406061183664755060087768893272045877076240875074170721123023531094241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P00LogP5 * (q11EdgeS005G032082P00LogY ^ 2)) = q11EdgeS005G032082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P00LogY ^ 2) 5 q11EdgeS005G032082P00LogP5 q11EdgeS005G032082P00LogP6 q11EdgeS005G032082P00LogP5_exact hBridge19
def q11EdgeS005G032082P00LogPositive : QI := ⟨((-1444736969121 : Rat) / 1099511627776), ((-1444736969119 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G032082P00LogPositive_exact : logPos q11EdgeS005G032082P00LogArgument q11EdgeS005G032082P00LogK = q11EdgeS005G032082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082P00LogArgument q11EdgeS005G032082P00LogK q11EdgeS005G032082P00LogDown q11EdgeS005G032082P00LogUp q11EdgeS005G032082P00LogY q11EdgeS005G032082P00LogH0 q11EdgeS005G032082P00LogP6 q11EdgeS005G032082P00LogPositive
    q11EdgeS005G032082P00LogDown_exact q11EdgeS005G032082P00LogUp_exact q11EdgeS005G032082P00LogY_exact q11EdgeS005G032082P00LogH0_exact q11EdgeS005G032082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P00LogDown = N3.frac (295491705353) (274877906944) := by simp only [q11EdgeS005G032082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P00LogUp = N3.frac (1181966821413) (1099511627776) := by simp only [q11EdgeS005G032082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P00LogY = N3.frac (20613798409) (570369612297) := by simp only [q11EdgeS005G032082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082P00LogH0 = N3.frac (467834737277488666389228470853718599472277161736282122370242663502177021662683832591295473616690631633945280456722286916) (467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955) := by simp only [q11EdgeS005G032082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P00LogP6 = N3.frac (5887030623946457894439384298076502004585115003831786361781066041158526431480773144990983712410876353171463587292480288403681) (1185431746037948663928002705164247054031295115425036210714042790893528283406061183664755060087768893272045877076240875074170721123023531094241) := by simp only [q11EdgeS005G032082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (295491705353 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (570369612297 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 570369612297 ≤ (20613798409 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G032082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20613798409 : Int) * (467834737277488666389228470853718599472277161736282122370242663502177021662683832591295473616690631633945280456722286916 : Int) * (266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635 : Int) = (9643850962965628862729809627221887337535335196206408091690851525845099057186590522940468981288638818221026292671840671383882316644 : Int) * 570369612297 * 467630974031922064670992901550129102945399276319907953265292524159109328689085686239011273263920561375100271425211172955 := by decide +kernel
  have hBridge21 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogH0) = N3.frac (9643850962965628862729809627221887337535335196206408091690851525845099057186590522940468981288638818221026292671840671383882316644) (266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (9643850962965628862729809627221887337535335196206408091690851525845099057186590522940468981288638818221026292671840671383882316644 : Int) * (266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635 : Int) = (19287701925931257725459619254443774675070670392412816183381703051690198114373181045880937962577277636442052585343681342767764633288 : Int) * 1 * 266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogH0)) = N3.frac (19287701925931257725459619254443774675070670392412816183381703051690198114373181045880937962577277636442052585343681342767764633288) (266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1185431746037948663928002705164247054031295115425036210714042790893528283406061183664755060087768893272045877076240875074170721123023531094241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (676134245392220545293804052066098791913754205889767767872154584175409569212719055946727253245729682447313578655972827826238765325727839870630163339481577 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20613798409 : Int) * (5887030623946457894439384298076502004585115003831786361781066041158526431480773144990983712410876353171463587292480288403681 : Int) * (676134245392220545293804052066098791913754205889767767872154584175409569212719055946727253245729682447313578655972827826238765325727839870630163339481577 : Int) = (121354062509641771045580069990628978782401954371069706608110437565557560670042808970305066370240236523301638199931162786759660547543529 : Int) * 570369612297 * 1185431746037948663928002705164247054031295115425036210714042790893528283406061183664755060087768893272045877076240875074170721123023531094241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogP6) = N3.frac (121354062509641771045580069990628978782401954371069706608110437565557560670042808970305066370240236523301638199931162786759660547543529) (676134245392220545293804052066098791913754205889767767872154584175409569212719055946727253245729682447313578655972827826238765325727839870630163339481577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (570369612297 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (20613798409 : Int) * (20613798409 : Int) * (325321494631830093616209 : Int) = (424928684846890931281 : Int) * 570369612297 * 570369612297 := by decide +kernel
  have hBridge36 : (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) = N3.frac (424928684846890931281) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G032082P00LogY ^ 2) = (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogY) := pow_two q11EdgeS005G032082P00LogY
  have hBridge38 : (q11EdgeS005G032082P00LogY ^ 2) = N3.frac (424928684846890931281) (325321494631830093616209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 325321494631830093616209 - (424928684846890931281 : Int) * 1) * (325321494631830093616209 : Int) = (324896565946983202684928 : Int) * 1 * 325321494631830093616209 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G032082P00LogY ^ 2)) = N3.frac (324896565946983202684928) (325321494631830093616209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (676134245392220545293804052066098791913754205889767767872154584175409569212719055946727253245729682447313578655972827826238765325727839870630163339481577 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (325321494631830093616209 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (675251091833616580732856777736881198653800506979067973425857748050243285147826701963509104544000537744500837216621893009349708812611340899899637376221184 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (324896565946983202684928 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (121354062509641771045580069990628978782401954371069706608110437565557560670042808970305066370240236523301638199931162786759660547543529 : Int) * 325321494631830093616209 * (675251091833616580732856777736881198653800506979067973425857748050243285147826701963509104544000537744500837216621893009349708812611340899899637376221184 : Int) = (121354062509641771045580069990628978782401954371069706608110437565557560670042808970305066370240236523301638199931162786759660547543529 : Int) * 676134245392220545293804052066098791913754205889767767872154584175409569212719055946727253245729682447313578655972827826238765325727839870630163339481577 * (324896565946983202684928 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogP6) / ((1 : Rat) - (q11EdgeS005G032082P00LogY ^ 2))) = N3.frac (121354062509641771045580069990628978782401954371069706608110437565557560670042808970305066370240236523301638199931162786759660547543529) (675251091833616580732856777736881198653800506979067973425857748050243285147826701963509104544000537744500837216621893009349708812611340899899637376221184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (675251091833616580732856777736881198653800506979067973425857748050243285147826701963509104544000537744500837216621893009349708812611340899899637376221184 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (337625545916808290366428388868440599326900253489533986712928874025121642573913350981754552272000268872250418608310946504674854406305670449949818688110592 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (121354062509641771045580069990628978782401954371069706608110437565557560670042808970305066370240236523301638199931162786759660547543529 : Int) * (337625545916808290366428388868440599326900253489533986712928874025121642573913350981754552272000268872250418608310946504674854406305670449949818688110592 : Int) = (121354062509641771045580069990628978782401954371069706608110437565557560670042808970305066370240236523301638199931162786759660547543529 : Int) * 1 * 675251091833616580732856777736881198653800506979067973425857748050243285147826701963509104544000537744500837216621893009349708812611340899899637376221184 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogP6) / ((1 : Rat) - (q11EdgeS005G032082P00LogY ^ 2)))) = N3.frac (121354062509641771045580069990628978782401954371069706608110437565557560670042808970305066370240236523301638199931162786759660547543529) (337625545916808290366428388868440599326900253489533986712928874025121642573913350981754552272000268872250418608310946504674854406305670449949818688110592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS005G032082P00LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G032082P00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G032082P00LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G032082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1181966821413 : Int) * 274877906944 - (295491705353 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G032082P00LogUp - q11EdgeS005G032082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1181966821412 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (295491705353 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1181966821412 : Int) = (1 : Int) * 1099511627776 * (295491705353 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G032082P00LogUp - q11EdgeS005G032082P00LogDown) / q11EdgeS005G032082P00LogDown) = N3.frac (1) (1181966821412) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (337625545916808290366428388868440599326900253489533986712928874025121642573913350981754552272000268872250418608310946504674854406305670449949818688110592 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((19287701925931257725459619254443774675070670392412816183381703051690198114373181045880937962577277636442052585343681342767764633288 : Int) * 337625545916808290366428388868440599326900253489533986712928874025121642573913350981754552272000268872250418608310946504674854406305670449949818688110592 - (121354062509641771045580069990628978782401954371069706608110437565557560670042808970305066370240236523301638199931162786759660547543529 : Int) * 266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635) * (129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920 : Int) = (9399762181116119658351955512953730695784787818929930316421669633720531733602494657382387192315853158066450445398330750149800508576367515006528973582766231 : Int) * 266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635 * 337625545916808290366428388868440599326900253489533986712928874025121642573913350981754552272000268872250418608310946504674854406305670449949818688110592 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogP6) / ((1 : Rat) - (q11EdgeS005G032082P00LogY ^ 2))))) = N3.frac (9399762181116119658351955512953730695784787818929930316421669633720531733602494657382387192315853158066450445398330750149800508576367515006528973582766231) (129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G032082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (12396415250584716014010899516520464967809352645251329887817155504195388068290390026853132498237619735318795315189334335737211126940506279299800891392000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((9399762181116119658351955512953730695784787818929930316421669633720531733602494657382387192315853158066450445398330750149800508576367515006528973582766231 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920) * (12396415250584716014010899516520464967809352645251329887817155504195388068290390026853132498237619735318795315189334335737211126940506279299800891392000000000000000000000 : Int) = (-16288649382740483966967198758824626896647982375462903839351282436872289359403017341976760055299821738698191656550444341142848550682378681735325197601187121127089127725337 : Int) * 129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogP6) / ((1 : Rat) - (q11EdgeS005G032082P00LogY ^ 2))))) + ((q11EdgeS005G032082P00LogK : Rat) * L2.hi)) = N3.frac (-16288649382740483966967198758824626896647982375462903839351282436872289359403017341976760055299821738698191656550444341142848550682378681735325197601187121127089127725337) (12396415250584716014010899516520464967809352645251329887817155504195388068290390026853132498237619735318795315189334335737211126940506279299800891392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (337625545916808290366428388868440599326900253489533986712928874025121642573913350981754552272000268872250418608310946504674854406305670449949818688110592 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((19287701925931257725459619254443774675070670392412816183381703051690198114373181045880937962577277636442052585343681342767764633288 : Int) * 337625545916808290366428388868440599326900253489533986712928874025121642573913350981754552272000268872250418608310946504674854406305670449949818688110592 + (121354062509641771045580069990628978782401954371069706608110437565557560670042808970305066370240236523301638199931162786759660547543529 : Int) * 266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635) * (129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920 : Int) = (9399762181116119751794583645377894400881441711714243978871174499444205821847531582861708908248816065201351550483312873092061922523362860811467595191283561 : Int) * 266722497356655862928113982119186226757263785994450272246651692190923693745229742115557048008154692349722535002297164349695961827635 * 337625545916808290366428388868440599326900253489533986712928874025121642573913350981754552272000268872250418608310946504674854406305670449949818688110592 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogP6) / ((1 : Rat) - (q11EdgeS005G032082P00LogY ^ 2))))) = N3.frac (9399762181116119751794583645377894400881441711714243978871174499444205821847531582861708908248816065201351550483312873092061922523362860811467595191283561) (129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1181966821412 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((9399762181116119751794583645377894400881441711714243978871174499444205821847531582861708908248816065201351550483312873092061922523362860811467595191283561 : Int) * 1181966821412 + (1 : Int) * 129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920) * (129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920 : Int) = (9399762181226093934506994849781373602689016139047628435635139948096781706339986864717767932094527877107014879598608842612933756675889062116391439737679721 : Int) * 129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920 * 1181966821412 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogP6) / ((1 : Rat) - (q11EdgeS005G032082P00LogY ^ 2))))) + ((q11EdgeS005G032082P00LogUp - q11EdgeS005G032082P00LogDown) / q11EdgeS005G032082P00LogDown)) = N3.frac (9399762181226093934506994849781373602689016139047628435635139948096781706339986864717767932094527877107014879598608842612933756675889062116391439737679721) (129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G032082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (12396415250584716014010899516520464967809352645251329887817155504195388068290390026853132498237619735318795315189334335737211126940506279299800891392000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((9399762181226093934506994849781373602689016139047628435635139948096781706339986864717767932094527877107014879598608842612933756675889062116391439737679721 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920) * (12396415250584716014010899516520464967809352645251329887817155504195388068290390026853132498237619735318795315189334335737211126940506279299800891392000000000000000000000 : Int) = (-16288649382729996002678962998404439395647923421267271154577342969483831952166303222987318717279440955684226484788958449848868326985868273723081726069531918619453881411303 : Int) * 129985835177971191791074929714349630740856597593470584884477616499671832390956640127975502624720103515816411164199714404299818946427683123230680194922577920 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogP6) / ((1 : Rat) - (q11EdgeS005G032082P00LogY ^ 2))))) + ((q11EdgeS005G032082P00LogUp - q11EdgeS005G032082P00LogDown) / q11EdgeS005G032082P00LogDown)) + ((q11EdgeS005G032082P00LogK : Rat) * L2.lo)) = N3.frac (-16288649382729996002678962998404439395647923421267271154577342969483831952166303222987318717279440955684226484788958449848868326985868273723081726069531918619453881411303) (12396415250584716014010899516520464967809352645251329887817155504195388068290390026853132498237619735318795315189334335737211126940506279299800891392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12396415250584716014010899516520464967809352645251329887817155504195388068290390026853132498237619735318795315189334335737211126940506279299800891392000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1444736969121 : Int) * 12396415250584716014010899516520464967809352645251329887817155504195388068290390026853132498237619735318795315189334335737211126940506279299800891392000000000000000000000 ≤ (-16288649382740483966967198758824626896647982375462903839351282436872289359403017341976760055299821738698191656550444341142848550682378681735325197601187121127089127725337 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-16288649382740483966967198758824626896647982375462903839351282436872289359403017341976760055299821738698191656550444341142848550682378681735325197601187121127089127725337 : Int) * 1099511627776 < ((-1444736969121 : Int)+1) * 12396415250584716014010899516520464967809352645251329887817155504195388068290390026853132498237619735318795315189334335737211126940506279299800891392000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogP6) / ((1 : Rat) - (q11EdgeS005G032082P00LogY ^ 2))))) + ((q11EdgeS005G032082P00LogK : Rat) * L2.hi))) = N3.frac (-1444736969121) 1099511627776 := root129_rdn_cert (-1444736969121 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12396415250584716014010899516520464967809352645251329887817155504195388068290390026853132498237619735318795315189334335737211126940506279299800891392000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1444736969119 : Int)-1) * 12396415250584716014010899516520464967809352645251329887817155504195388068290390026853132498237619735318795315189334335737211126940506279299800891392000000000000000000000 < (-16288649382729996002678962998404439395647923421267271154577342969483831952166303222987318717279440955684226484788958449848868326985868273723081726069531918619453881411303 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-16288649382729996002678962998404439395647923421267271154577342969483831952166303222987318717279440955684226484788958449848868326985868273723081726069531918619453881411303 : Int) * 1099511627776 ≤ (-1444736969119 : Int) * 12396415250584716014010899516520464967809352645251329887817155504195388068290390026853132498237619735318795315189334335737211126940506279299800891392000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogP6) / ((1 : Rat) - (q11EdgeS005G032082P00LogY ^ 2))))) + ((q11EdgeS005G032082P00LogUp - q11EdgeS005G032082P00LogDown) / q11EdgeS005G032082P00LogDown)) + ((q11EdgeS005G032082P00LogK : Rat) * L2.lo))) = N3.frac (-1444736969119) 1099511627776 := root129_rup_cert (-1444736969119 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G032082P00LogPositive.lo = N3.frac (-1444736969121) (1099511627776) := by simp only [q11EdgeS005G032082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G032082P00LogPositive.hi = N3.frac (-1444736969119) (1099511627776) := by simp only [q11EdgeS005G032082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1444736969121 : Int) * 1099511627776 = (-1444736969121 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogP6) / ((1 : Rat) - (q11EdgeS005G032082P00LogY ^ 2))))) + ((q11EdgeS005G032082P00LogK : Rat) * L2.hi))) = q11EdgeS005G032082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1444736969119 : Int) * 1099511627776 = (-1444736969119 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P00LogY * q11EdgeS005G032082P00LogP6) / ((1 : Rat) - (q11EdgeS005G032082P00LogY ^ 2))))) + ((q11EdgeS005G032082P00LogUp - q11EdgeS005G032082P00LogDown) / q11EdgeS005G032082P00LogDown)) + ((q11EdgeS005G032082P00LogK : Rat) * L2.lo))) = q11EdgeS005G032082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G032082P00LogValue : QI := ⟨((-1444736969121 : Rat) / 1099511627776), ((-1444736969119 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G032082P00LogValue_exact : logI q11EdgeS005G032082P00LogArgument = q11EdgeS005G032082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082P00LogArgument q11EdgeS005G032082P00LogK q11EdgeS005G032082P00LogPositive q11EdgeS005G032082P00LogValue q11EdgeS005G032082P00LogK_exact q11EdgeS005G032082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P00LogArgument = N3.frac (9576845786793872744929545817856538642709761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35635021590241195227939553323391644025000000 < (9576845786793872744929545817856538642709761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P00LogPositive.lo = N3.frac (-1444736969121) (1099511627776) := by simp only [q11EdgeS005G032082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082P00LogPositive.hi = N3.frac (-1444736969119) (1099511627776) := by simp only [q11EdgeS005G032082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082P00LogValue.lo = N3.frac (-1444736969121) (1099511627776) := by simp only [q11EdgeS005G032082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082P00LogValue.hi = N3.frac (-1444736969119) (1099511627776) := by simp only [q11EdgeS005G032082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1444736969121 : Int) * 1099511627776 = (-1444736969121 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P00LogPositive.lo = q11EdgeS005G032082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1444736969119 : Int) * 1099511627776 = (-1444736969119 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082P00LogPositive.hi = q11EdgeS005G032082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082P00AtanMagnitude : Rat := ((208630773528781510841 : Rat) / 273323735470000000000)
def q11EdgeS005G032082P00AtanReduced : Rat := ((208630773528781510841 : Rat) / 273323735470000000000)
def q11EdgeS005G032082P00AtanRatio : Rat := ((14551887705126043364 : Rat) / 1719187262466344532523)
def q11EdgeS005G032082P00AtanDown : Rat := ((1163338201 : Rat) / 137438953472)
def q11EdgeS005G032082P00AtanUp : Rat := ((9306705609 : Rat) / 1099511627776)
def q11EdgeS005G032082P00AtanIndex : Nat := 3
theorem q11EdgeS005G032082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082P00AtanArgument = q11EdgeS005G032082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082P00AtanArgument = N3.frac (-208630773528781510841) (273323735470000000000) := by simp only [q11EdgeS005G032082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (273323735470000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-208630773528781510841 : Int) * 1 < (0 : Int) * 273323735470000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G032082P00AtanArgument) = N3.frac (208630773528781510841) (273323735470000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-208630773528781510841) (273323735470000000000))
  have hBridge8 : q11EdgeS005G032082P00AtanMagnitude = N3.frac (208630773528781510841) (273323735470000000000) := by simp only [q11EdgeS005G032082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (273323735470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (273323735470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (208630773528781510841 : Int) * 273323735470000000000 = (208630773528781510841 : Int) * 273323735470000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G032082P00AtanArgument) = q11EdgeS005G032082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G032082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082P00AtanMagnitude = q11EdgeS005G032082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G032082P00AtanMagnitude = N3.frac (208630773528781510841) (273323735470000000000) := by simp only [q11EdgeS005G032082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (273323735470000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (208630773528781510841 : Int) * 1 ≤ (1 : Int) * 273323735470000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G032082P00AtanReduced = N3.frac (208630773528781510841) (273323735470000000000) := by simp only [q11EdgeS005G032082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (273323735470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (273323735470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (208630773528781510841 : Int) * 273323735470000000000 = (208630773528781510841 : Int) * 273323735470000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082P00AtanMagnitude = q11EdgeS005G032082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G032082P00AtanIndex_exact : atIdx q11EdgeS005G032082P00AtanReduced = q11EdgeS005G032082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G032082P00AtanReduced = N3.frac (208630773528781510841) (273323735470000000000) := by simp only [q11EdgeS005G032082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (273323735470000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 273323735470000000000 ≤ (208630773528781510841 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (273323735470000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 273323735470000000000 ≤ (208630773528781510841 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (273323735470000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 273323735470000000000 ≤ (208630773528781510841 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G032082P00AtanIndex]
theorem q11EdgeS005G032082P00AtanRatio_exact : (q11EdgeS005G032082P00AtanReduced - (q11EdgeS005G032082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082P00AtanReduced * ((q11EdgeS005G032082P00AtanIndex : Rat) / 4)) = q11EdgeS005G032082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G032082P00AtanReduced = N3.frac (208630773528781510841) (273323735470000000000) := by simp only [q11EdgeS005G032082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G032082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G032082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G032082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (273323735470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (273323735470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((208630773528781510841 : Int) * 4 - (3 : Int) * 273323735470000000000) * (273323735470000000000 : Int) = (3637971926281510841 : Int) * 273323735470000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P00AtanReduced - ((q11EdgeS005G032082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3637971926281510841) (273323735470000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (273323735470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1093294941880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (208630773528781510841 : Int) * (3 : Int) * (1093294941880000000000 : Int) = (625892320586344532523 : Int) * 273323735470000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P00AtanReduced * ((q11EdgeS005G032082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (625892320586344532523) (1093294941880000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1093294941880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1093294941880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1093294941880000000000 + (625892320586344532523 : Int) * 1) * (1093294941880000000000 : Int) = (1719187262466344532523 : Int) * 1 * 1093294941880000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082P00AtanReduced * ((q11EdgeS005G032082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1719187262466344532523) (1093294941880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (273323735470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1093294941880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1719187262466344532523 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1719187262466344532523 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3637971926281510841 : Int) * 1093294941880000000000 * (1719187262466344532523 : Int) = (14551887705126043364 : Int) * 273323735470000000000 * (1719187262466344532523 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082P00AtanReduced - ((q11EdgeS005G032082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P00AtanReduced * ((q11EdgeS005G032082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14551887705126043364) (1719187262466344532523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082P00AtanRatio = N3.frac (14551887705126043364) (1719187262466344532523) := by simp only [q11EdgeS005G032082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1719187262466344532523 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1719187262466344532523 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (14551887705126043364 : Int) * 1719187262466344532523 = (14551887705126043364 : Int) * 1719187262466344532523 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082P00AtanReduced - ((q11EdgeS005G032082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P00AtanReduced * ((q11EdgeS005G032082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082P00AtanDown_exact : rdn q11EdgeS005G032082P00AtanRatio = q11EdgeS005G032082P00AtanDown := by
  have hBridge1 : q11EdgeS005G032082P00AtanRatio = N3.frac (14551887705126043364) (1719187262466344532523) := by simp only [q11EdgeS005G032082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1719187262466344532523 : Nat) := by decide +kernel
  have hInt3 : (9306705608 : Int) * 1719187262466344532523 ≤ (14551887705126043364 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (14551887705126043364 : Int) * 1099511627776 < ((9306705608 : Int)+1) * 1719187262466344532523 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082P00AtanRatio) = N3.frac (9306705608) 1099511627776 := root129_rdn_cert (9306705608 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9306705608 : Int) * 137438953472 = (1163338201 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082P00AtanRatio) = q11EdgeS005G032082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082P00AtanUp_exact : rup q11EdgeS005G032082P00AtanRatio = q11EdgeS005G032082P00AtanUp := by
  have hBridge1 : q11EdgeS005G032082P00AtanRatio = N3.frac (14551887705126043364) (1719187262466344532523) := by simp only [q11EdgeS005G032082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1719187262466344532523 : Nat) := by decide +kernel
  have hInt3 : ((9306705609 : Int)-1) * 1719187262466344532523 < (14551887705126043364 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (14551887705126043364 : Int) * 1099511627776 ≤ (9306705609 : Int) * 1719187262466344532523 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082P00AtanRatio) = N3.frac (9306705609) 1099511627776 := root129_rup_cert (9306705609 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P00AtanUp = N3.frac (9306705609) (1099511627776) := by simp only [q11EdgeS005G032082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9306705609 : Int) * 1099511627776 = (9306705609 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082P00AtanRatio) = q11EdgeS005G032082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082P00AtanH0 : Rat := ((8332805850066613637658478589055795116414113538170544035447691409082349231145073762510176112381930983530250602319157 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G032082P00AtanH1 : Rat := ((147042213596431092558141026732625275416541180911913073324412954094883026108353336065069255803 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G032082P00AtanH2 : Rat := ((4670571741132945818962210732533804908081902663049183270369434611019477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G032082P00AtanH3 : Rat := ((35322412068947954773735451837637258626604671839 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G032082P00AtanH4 : Rat := ((207771945044335236155015 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G032082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P00AtanP1 : Rat := ((1353355769905916401 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G032082P00AtanP2 : Rat := ((1831571839937635736870819263600792801 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G032082P00AtanP3 : Rat := ((2478768317576794894123940289345460239409719484028629201 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G032082P00AtanP4 : Rat := ((3354655404852536343664373863197143883828003004156500129726003315733425601 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G032082P00AtanP5 : Rat := ((4540042248203248005939554627704800181567716610141157013956579614938374043148933764859182001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G032082P00AtanP6 : Rat := ((6144292372222494307256277670746126506590144209401631118419947601444098465810402086832364216922924199149898401 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G032082P00AtanH6_exact : hsum (-q11EdgeS005G032082P00AtanDown ^ 2) 6 0 = q11EdgeS005G032082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge8 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (-1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082P00AtanH5_exact : hsum (-q11EdgeS005G032082P00AtanDown ^ 2) 5 1 = q11EdgeS005G032082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge8 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (-1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1353355769905916401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH6)) = q11EdgeS005G032082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P00AtanDown ^ 2) 5 0 q11EdgeS005G032082P00AtanH6 q11EdgeS005G032082P00AtanH5 q11EdgeS005G032082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cc80894b61cd2e38 : q11EdgeS005G032082P00AtanH4 = N3.frac (207771945044335236155015) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanH4_exact : hsum (-q11EdgeS005G032082P00AtanDown ^ 2) 4 2 = q11EdgeS005G032082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge8 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (-1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P00AtanH4 = N3.frac (207771945044335236155015) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_cc80894b61cd2e38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1353355769905916401 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-1353355769905916401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH5) = N3.frac (-1353355769905916401) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-1353355769905916401 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207771945044335236155015 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH5)) = N3.frac (207771945044335236155015) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207771945044335236155015 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207771945044335236155015 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH5)) = q11EdgeS005G032082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P00AtanDown ^ 2) 4 1 q11EdgeS005G032082P00AtanH5 q11EdgeS005G032082P00AtanH4 q11EdgeS005G032082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_17e3a20c997715cd : q11EdgeS005G032082P00AtanH3 = N3.frac (35322412068947954773735451837637258626604671839) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanH3_exact : hsum (-q11EdgeS005G032082P00AtanDown ^ 2) 3 3 = q11EdgeS005G032082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge8 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (-1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P00AtanH3 = N3.frac (35322412068947954773735451837637258626604671839) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_17e3a20c997715cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P00AtanH4 = N3.frac (207771945044335236155015) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_cc80894b61cd2e38
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1353355769905916401 : Int) * (207771945044335236155015 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-281189360650326065303700891106571266901015 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH4) = N3.frac (-281189360650326065303700891106571266901015) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-281189360650326065303700891106571266901015 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35322412068947954773735451837637258626604671839 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH4)) = N3.frac (35322412068947954773735451837637258626604671839) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35322412068947954773735451837637258626604671839 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35322412068947954773735451837637258626604671839 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH4)) = q11EdgeS005G032082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P00AtanDown ^ 2) 3 2 q11EdgeS005G032082P00AtanH4 q11EdgeS005G032082P00AtanH3 q11EdgeS005G032082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6331e721cfc3d64d : q11EdgeS005G032082P00AtanH2 = N3.frac (4670571741132945818962210732533804908081902663049183270369434611019477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanH2_exact : hsum (-q11EdgeS005G032082P00AtanDown ^ 2) 2 4 = q11EdgeS005G032082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge8 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (-1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P00AtanH2 = N3.frac (4670571741132945818962210732533804908081902663049183270369434611019477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6331e721cfc3d64d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P00AtanH3 = N3.frac (35322412068947954773735451837637258626604671839) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_17e3a20c997715cd
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1353355769905916401 : Int) * (35322412068947954773735451837637258626604671839 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-47803790180505092769926258469221225146521631194182396353172931439 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH3) = N3.frac (-47803790180505092769926258469221225146521631194182396353172931439) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-47803790180505092769926258469221225146521631194182396353172931439 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670571741132945818962210732533804908081902663049183270369434611019477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH3)) = N3.frac (4670571741132945818962210732533804908081902663049183270369434611019477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670571741132945818962210732533804908081902663049183270369434611019477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670571741132945818962210732533804908081902663049183270369434611019477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH3)) = q11EdgeS005G032082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P00AtanDown ^ 2) 2 3 q11EdgeS005G032082P00AtanH3 q11EdgeS005G032082P00AtanH2 q11EdgeS005G032082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b9766fe075c56ab3 : q11EdgeS005G032082P00AtanH1 = N3.frac (147042213596431092558141026732625275416541180911913073324412954094883026108353336065069255803) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanH1_exact : hsum (-q11EdgeS005G032082P00AtanDown ^ 2) 1 5 = q11EdgeS005G032082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge8 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (-1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P00AtanH1 = N3.frac (147042213596431092558141026732625275416541180911913073324412954094883026108353336065069255803) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b9766fe075c56ab3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P00AtanH2 = N3.frac (4670571741132945818962210732533804908081902663049183270369434611019477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6331e721cfc3d64d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1353355769905916401 : Int) * (4670571741132945818962210732533804908081902663049183270369434611019477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-6320945214621794362396399426710584361693755846699768383434592886373968312532412544742277 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH2) = N3.frac (-6320945214621794362396399426710584361693755846699768383434592886373968312532412544742277) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-6320945214621794362396399426710584361693755846699768383434592886373968312532412544742277 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147042213596431092558141026732625275416541180911913073324412954094883026108353336065069255803 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH2)) = N3.frac (147042213596431092558141026732625275416541180911913073324412954094883026108353336065069255803) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147042213596431092558141026732625275416541180911913073324412954094883026108353336065069255803 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147042213596431092558141026732625275416541180911913073324412954094883026108353336065069255803 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH2)) = q11EdgeS005G032082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P00AtanDown ^ 2) 1 4 q11EdgeS005G032082P00AtanH2 q11EdgeS005G032082P00AtanH1 q11EdgeS005G032082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_650da6dff084515e : q11EdgeS005G032082P00AtanH0 = N3.frac (8332805850066613637658478589055795116414113538170544035447691409082349231145073762510176112381930983530250602319157) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanH0_exact : hsum (-q11EdgeS005G032082P00AtanDown ^ 2) 0 6 = q11EdgeS005G032082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge8 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (-1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P00AtanH0 = N3.frac (8332805850066613637658478589055795116414113538170544035447691409082349231145073762510176112381930983530250602319157) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_650da6dff084515e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P00AtanH1 = N3.frac (147042213596431092558141026732625275416541180911913073324412954094883026108353336065069255803) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b9766fe075c56ab3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1353355769905916401 : Int) * (147042213596431092558141026732625275416541180911913073324412954094883026108353336065069255803 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-199000428190468209860885248258950639188254564000197001090124469373543405575332249982125726969937819539802125003 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH1) = N3.frac (-199000428190468209860885248258950639188254564000197001090124469373543405575332249982125726969937819539802125003) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-199000428190468209860885248258950639188254564000197001090124469373543405575332249982125726969937819539802125003 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332805850066613637658478589055795116414113538170544035447691409082349231145073762510176112381930983530250602319157 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH1)) = N3.frac (8332805850066613637658478589055795116414113538170544035447691409082349231145073762510176112381930983530250602319157) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332805850066613637658478589055795116414113538170544035447691409082349231145073762510176112381930983530250602319157 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332805850066613637658478589055795116414113538170544035447691409082349231145073762510176112381930983530250602319157 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P00AtanDown ^ 2)) * q11EdgeS005G032082P00AtanH1)) = q11EdgeS005G032082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P00AtanDown ^ 2) 0 5 q11EdgeS005G032082P00AtanH1 q11EdgeS005G032082P00AtanH0 q11EdgeS005G032082P00AtanH1_exact hBridge33
theorem q11EdgeS005G032082P00AtanP0_exact : (q11EdgeS005G032082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G032082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_668836c3791cc6cb : q11EdgeS005G032082P00AtanP1 = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanP1_exact : (q11EdgeS005G032082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G032082P00AtanP1 = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_668836c3791cc6cb
  have hBridge2 : q11EdgeS005G032082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge10 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1353355769905916401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P00AtanP0 * (q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1353355769905916401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (1353355769905916401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P00AtanP0 * (q11EdgeS005G032082P00AtanDown ^ 2)) = q11EdgeS005G032082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P00AtanDown ^ 2) 0 q11EdgeS005G032082P00AtanP0 q11EdgeS005G032082P00AtanP1 q11EdgeS005G032082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_69af13ff9c825cbb : q11EdgeS005G032082P00AtanP2 = N3.frac (1831571839937635736870819263600792801) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanP2_exact : (q11EdgeS005G032082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G032082P00AtanP2 = N3.frac (1831571839937635736870819263600792801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_69af13ff9c825cbb
  have hBridge2 : q11EdgeS005G032082P00AtanP1 = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_668836c3791cc6cb
  have hBridge3 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge10 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1353355769905916401 : Int) * (1353355769905916401 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1831571839937635736870819263600792801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P00AtanP1 * (q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (1831571839937635736870819263600792801) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1831571839937635736870819263600792801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1831571839937635736870819263600792801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P00AtanP1 * (q11EdgeS005G032082P00AtanDown ^ 2)) = q11EdgeS005G032082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P00AtanDown ^ 2) 1 q11EdgeS005G032082P00AtanP1 q11EdgeS005G032082P00AtanP2 q11EdgeS005G032082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c1deb78c53229bd6 : q11EdgeS005G032082P00AtanP3 = N3.frac (2478768317576794894123940289345460239409719484028629201) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanP3_exact : (q11EdgeS005G032082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G032082P00AtanP3 = N3.frac (2478768317576794894123940289345460239409719484028629201) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c1deb78c53229bd6
  have hBridge2 : q11EdgeS005G032082P00AtanP2 = N3.frac (1831571839937635736870819263600792801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_69af13ff9c825cbb
  have hBridge3 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge10 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1831571839937635736870819263600792801 : Int) * (1353355769905916401 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2478768317576794894123940289345460239409719484028629201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P00AtanP2 * (q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (2478768317576794894123940289345460239409719484028629201) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2478768317576794894123940289345460239409719484028629201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2478768317576794894123940289345460239409719484028629201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P00AtanP2 * (q11EdgeS005G032082P00AtanDown ^ 2)) = q11EdgeS005G032082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P00AtanDown ^ 2) 2 q11EdgeS005G032082P00AtanP2 q11EdgeS005G032082P00AtanP3 q11EdgeS005G032082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_50310a3bddb084f6 : q11EdgeS005G032082P00AtanP4 = N3.frac (3354655404852536343664373863197143883828003004156500129726003315733425601) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanP4_exact : (q11EdgeS005G032082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G032082P00AtanP4 = N3.frac (3354655404852536343664373863197143883828003004156500129726003315733425601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_50310a3bddb084f6
  have hBridge2 : q11EdgeS005G032082P00AtanP3 = N3.frac (2478768317576794894123940289345460239409719484028629201) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c1deb78c53229bd6
  have hBridge3 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge10 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2478768317576794894123940289345460239409719484028629201 : Int) * (1353355769905916401 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (3354655404852536343664373863197143883828003004156500129726003315733425601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P00AtanP3 * (q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (3354655404852536343664373863197143883828003004156500129726003315733425601) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3354655404852536343664373863197143883828003004156500129726003315733425601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (3354655404852536343664373863197143883828003004156500129726003315733425601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P00AtanP3 * (q11EdgeS005G032082P00AtanDown ^ 2)) = q11EdgeS005G032082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P00AtanDown ^ 2) 3 q11EdgeS005G032082P00AtanP3 q11EdgeS005G032082P00AtanP4 q11EdgeS005G032082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b268c7bede1e8b14 : q11EdgeS005G032082P00AtanP5 = N3.frac (4540042248203248005939554627704800181567716610141157013956579614938374043148933764859182001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanP5_exact : (q11EdgeS005G032082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G032082P00AtanP5 = N3.frac (4540042248203248005939554627704800181567716610141157013956579614938374043148933764859182001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b268c7bede1e8b14
  have hBridge2 : q11EdgeS005G032082P00AtanP4 = N3.frac (3354655404852536343664373863197143883828003004156500129726003315733425601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_50310a3bddb084f6
  have hBridge3 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge10 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3354655404852536343664373863197143883828003004156500129726003315733425601 : Int) * (1353355769905916401 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (4540042248203248005939554627704800181567716610141157013956579614938374043148933764859182001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P00AtanP4 * (q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (4540042248203248005939554627704800181567716610141157013956579614938374043148933764859182001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4540042248203248005939554627704800181567716610141157013956579614938374043148933764859182001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (4540042248203248005939554627704800181567716610141157013956579614938374043148933764859182001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P00AtanP4 * (q11EdgeS005G032082P00AtanDown ^ 2)) = q11EdgeS005G032082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P00AtanDown ^ 2) 4 q11EdgeS005G032082P00AtanP4 q11EdgeS005G032082P00AtanP5 q11EdgeS005G032082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_332ea04444727104 : q11EdgeS005G032082P00AtanP6 = N3.frac (6144292372222494307256277670746126506590144209401631118419947601444098465810402086832364216922924199149898401) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanP6_exact : (q11EdgeS005G032082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G032082P00AtanP6 = N3.frac (6144292372222494307256277670746126506590144209401631118419947601444098465810402086832364216922924199149898401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_332ea04444727104
  have hBridge2 : q11EdgeS005G032082P00AtanP5 = N3.frac (4540042248203248005939554627704800181567716610141157013956579614938374043148933764859182001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b268c7bede1e8b14
  have hBridge3 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1163338201 : Int) * (1163338201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1353355769905916401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P00AtanDown ^ 2) = (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanDown) := pow_two q11EdgeS005G032082P00AtanDown
  have hBridge10 : (q11EdgeS005G032082P00AtanDown ^ 2) = N3.frac (1353355769905916401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4540042248203248005939554627704800181567716610141157013956579614938374043148933764859182001 : Int) * (1353355769905916401 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (6144292372222494307256277670746126506590144209401631118419947601444098465810402086832364216922924199149898401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P00AtanP5 * (q11EdgeS005G032082P00AtanDown ^ 2)) = N3.frac (6144292372222494307256277670746126506590144209401631118419947601444098465810402086832364216922924199149898401) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6144292372222494307256277670746126506590144209401631118419947601444098465810402086832364216922924199149898401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (6144292372222494307256277670746126506590144209401631118419947601444098465810402086832364216922924199149898401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P00AtanP5 * (q11EdgeS005G032082P00AtanDown ^ 2)) = q11EdgeS005G032082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P00AtanDown ^ 2) 5 q11EdgeS005G032082P00AtanP5 q11EdgeS005G032082P00AtanP6 q11EdgeS005G032082P00AtanP5_exact hBridge19
def q11EdgeS005G032082P00AtanSeries : QI := ⟨((2380456688079210247388762210781073517752422414952830659407948505323982748880108575271011051086211355927193075958726922305066832000640294556262940479 : Rat) / (45045 * 2 ^ 481)), ((2380456688334995015637946732072156856219278206669918430610375521759563410076017082652283924848215364424358010500404002356058555077549459803875885249 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G032082P00AtanShifted : QI := ⟨((17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143 : Rat) / (4295825958251953125 * 2 ^ 481)), ((17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G032082P00AtanPositive : QI := ⟨((17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143 : Rat) / (4295825958251953125 * 2 ^ 481)), ((17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G032082P00AtanValue : QI := ⟨((-716843434961 : Rat) / 1099511627776), ((-716843434959 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e8e9b9f171013146 : q11EdgeS005G032082P00AtanSeries.lo = N3.frac (2380456688079210247388762210781073517752422414952830659407948505323982748880108575271011051086211355927193075958726922305066832000640294556262940479) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_adcd50a335777d61 : q11EdgeS005G032082P00AtanSeries.hi = N3.frac (2380456688334995015637946732072156856219278206669918430610375521759563410076017082652283924848215364424358010500404002356058555077549459803875885249) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanSeries_exact : atser q11EdgeS005G032082P00AtanRatio = q11EdgeS005G032082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082P00AtanRatio q11EdgeS005G032082P00AtanDown q11EdgeS005G032082P00AtanUp q11EdgeS005G032082P00AtanH0 q11EdgeS005G032082P00AtanP6 q11EdgeS005G032082P00AtanSeries
    q11EdgeS005G032082P00AtanDown_exact q11EdgeS005G032082P00AtanUp_exact q11EdgeS005G032082P00AtanH0_exact q11EdgeS005G032082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P00AtanDown = N3.frac (1163338201) (137438953472) := by simp only [q11EdgeS005G032082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P00AtanUp = N3.frac (9306705609) (1099511627776) := by simp only [q11EdgeS005G032082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P00AtanH0 = N3.frac (8332805850066613637658478589055795116414113538170544035447691409082349231145073762510176112381930983530250602319157) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_650da6dff084515e
  have hBridge7 : q11EdgeS005G032082P00AtanP6 = N3.frac (6144292372222494307256277670746126506590144209401631118419947601444098465810402086832364216922924199149898401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_332ea04444727104
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (1163338201 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G032082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1163338201 : Int) * (8332805850066613637658478589055795116414113538170544035447691409082349231145073762510176112381930983530250602319157 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (9693871366898770039395680334189186979353780414505065529388997553445015215414043280890889522771569415286242364781134532216557 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanH0) = N3.frac (9693871366898770039395680334189186979353780414505065529388997553445015215414043280890889522771569415286242364781134532216557) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1163338201 : Int) * (6144292372222494307256277670746126506590144209401631118419947601444098465810402086832364216922924199149898401 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (7147890034719338899136259311442269137894993008895860831768279805178242511282733170782208376691888393498408535152116601 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanP6) = N3.frac (7147890034719338899136259311442269137894993008895860831768279805178242511282733170782208376691888393498408535152116601) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7147890034719338899136259311442269137894993008895860831768279805178242511282733170782208376691888393498408535152116601 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (7147890034719338899136259311442269137894993008895860831768279805178242511282733170782208376691888393498408535152116601 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanP6) / (13 : Rat)) = N3.frac (7147890034719338899136259311442269137894993008895860831768279805178242511282733170782208376691888393498408535152116601) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((9693871366898770039395680334189186979353780414505065529388997553445015215414043280890889522771569415286242364781134532216557 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (7147890034719338899136259311442269137894993008895860831768279805178242511282733170782208376691888393498408535152116601 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2380456688079210247388762210781073517752422414952830659407948505323982748880108575271011051086211355927193075958726922305066832000640294556262940479 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanH0) - ((q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanP6) / (13 : Rat))) = N3.frac (2380456688079210247388762210781073517752422414952830659407948505323982748880108575271011051086211355927193075958726922305066832000640294556262940479) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((9693871366898770039395680334189186979353780414505065529388997553445015215414043280890889522771569415286242364781134532216557 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (7147890034719338899136259311442269137894993008895860831768279805178242511282733170782208376691888393498408535152116601 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2380456688079210247388762260315951458357440985967107687702873630936284300528424139425190100971431959116533949479430972779853398944611443160430985409 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanH0) + ((q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanP6) / (13 : Rat))) = N3.frac (2380456688079210247388762260315951458357440985967107687702873630936284300528424139425190100971431959116533949479430972779853398944611443160430985409) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((9306705609 : Int) * 137438953472 - (1163338201 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082P00AtanUp - q11EdgeS005G032082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2380456688079210247388762260315951458357440985967107687702873630936284300528424139425190100971431959116533949479430972779853398944611443160430985409 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2380456688334995015637946732072156856219278206669918430610375521759563410076017082652283924848215364424358010500404002356058555077549459803875885249 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanH0) + ((q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P00AtanUp - q11EdgeS005G032082P00AtanDown)) = N3.frac (2380456688334995015637946732072156856219278206669918430610375521759563410076017082652283924848215364424358010500404002356058555077549459803875885249) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G032082P00AtanSeries.lo = N3.frac (2380456688079210247388762210781073517752422414952830659407948505323982748880108575271011051086211355927193075958726922305066832000640294556262940479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8e9b9f171013146
  have hBridge52 : q11EdgeS005G032082P00AtanSeries.hi = N3.frac (2380456688334995015637946732072156856219278206669918430610375521759563410076017082652283924848215364424358010500404002356058555077549459803875885249) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_adcd50a335777d61
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2380456688079210247388762210781073517752422414952830659407948505323982748880108575271011051086211355927193075958726922305066832000640294556262940479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2380456688079210247388762210781073517752422414952830659407948505323982748880108575271011051086211355927193075958726922305066832000640294556262940479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanH0) - ((q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanP6) / (13 : Rat))) = q11EdgeS005G032082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2380456688334995015637946732072156856219278206669918430610375521759563410076017082652283924848215364424358010500404002356058555077549459803875885249 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2380456688334995015637946732072156856219278206669918430610375521759563410076017082652283924848215364424358010500404002356058555077549459803875885249 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanH0) + ((q11EdgeS005G032082P00AtanDown * q11EdgeS005G032082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P00AtanUp - q11EdgeS005G032082P00AtanDown)) = q11EdgeS005G032082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_86a946a6f231b4ca : q11EdgeS005G032082P00AtanShifted.lo = N3.frac (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29dcf575d26b3812 : q11EdgeS005G032082P00AtanShifted.hi = N3.frac (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanShifted_exact : atanS q11EdgeS005G032082P00AtanReduced = q11EdgeS005G032082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082P00AtanReduced q11EdgeS005G032082P00AtanRatio q11EdgeS005G032082P00AtanIndex q11EdgeS005G032082P00AtanSeries q11EdgeS005G032082P00AtanShifted
    q11EdgeS005G032082P00AtanIndex_exact q11EdgeS005G032082P00AtanRatio_exact q11EdgeS005G032082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P00AtanSeries.lo = N3.frac (2380456688079210247388762210781073517752422414952830659407948505323982748880108575271011051086211355927193075958726922305066832000640294556262940479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8e9b9f171013146
  have hBridge9 : q11EdgeS005G032082P00AtanSeries.hi = N3.frac (2380456688334995015637946732072156856219278206669918430610375521759563410076017082652283924848215364424358010500404002356058555077549459803875885249) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_adcd50a335777d61
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (2380456688079210247388762210781073517752422414952830659407948505323982748880108575271011051086211355927193075958726922305066832000640294556262940479 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G032082P00AtanSeries.lo) = N3.frac (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (2380456688334995015637946732072156856219278206669918430610375521759563410076017082652283924848215364424358010500404002356058555077549459803875885249 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G032082P00AtanSeries.hi) = N3.frac (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082P00AtanShifted.lo = N3.frac (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_86a946a6f231b4ca
  have hBridge21 : q11EdgeS005G032082P00AtanShifted.hi = N3.frac (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_29dcf575d26b3812
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G032082P00AtanSeries.lo) = q11EdgeS005G032082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G032082P00AtanSeries.hi) = q11EdgeS005G032082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d6eb4cfdaceb38b9 : q11EdgeS005G032082P00AtanPositive.lo = N3.frac (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c40de759c3ff3fa5 : q11EdgeS005G032082P00AtanPositive.hi = N3.frac (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G032082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P00AtanPositive_exact : atanP q11EdgeS005G032082P00AtanMagnitude = q11EdgeS005G032082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082P00AtanMagnitude q11EdgeS005G032082P00AtanReduced q11EdgeS005G032082P00AtanShifted q11EdgeS005G032082P00AtanPositive
    q11EdgeS005G032082P00AtanReduced_exact q11EdgeS005G032082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P00AtanMagnitude = N3.frac (208630773528781510841) (273323735470000000000) := by simp only [q11EdgeS005G032082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (273323735470000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (208630773528781510841 : Int) * 1 ≤ (1 : Int) * 273323735470000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P00AtanShifted.lo = N3.frac (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_86a946a6f231b4ca
  have hBridge10 : q11EdgeS005G032082P00AtanShifted.hi = N3.frac (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_29dcf575d26b3812
  have hBridge11 : q11EdgeS005G032082P00AtanPositive.lo = N3.frac (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6eb4cfdaceb38b9
  have hBridge12 : q11EdgeS005G032082P00AtanPositive.hi = N3.frac (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c40de759c3ff3fa5
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G032082P00AtanShifted.lo = q11EdgeS005G032082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G032082P00AtanShifted.hi = q11EdgeS005G032082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G032082P00AtanValue_exact : atanI q11EdgeS005G032082P00AtanArgument = q11EdgeS005G032082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082P00AtanArgument q11EdgeS005G032082P00AtanMagnitude q11EdgeS005G032082P00AtanPositive q11EdgeS005G032082P00AtanValue
    q11EdgeS005G032082P00AtanMagnitude_exact q11EdgeS005G032082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P00AtanArgument = N3.frac (-208630773528781510841) (273323735470000000000) := by simp only [q11EdgeS005G032082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (273323735470000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-208630773528781510841 : Int) * 1 < (0 : Int) * 273323735470000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P00AtanPositive.lo = N3.frac (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6eb4cfdaceb38b9
  have hBridge10 : q11EdgeS005G032082P00AtanPositive.hi = N3.frac (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c40de759c3ff3fa5
  have hBridge11 : (-q11EdgeS005G032082P00AtanPositive.hi) = N3.frac (-17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-716843434961 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10833288229278608303474345428882561393648177675795959336188173624596881652690455157377104529913708379747591794715112598648501096646110491663276923683851491919003648 rfl
  have hInt14 : (-17486346424326459163016860395185958449230869095915501974277877194897364076826407033448526750100118796508376228619764639349666341562252857440232990013399236955880177 : Int) * 1099511627776 < ((-716843434961 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15987688685887077362149137697954821159918870079701710931002897932700800151038858189165099070491983881165189751374777181076660277345577437799507076316148508080996351 rfl
  have hBridge15 : (rdn (-q11EdgeS005G032082P00AtanPositive.hi)) = N3.frac (-716843434961) 1099511627776 := root129_rdn_cert (-716843434961 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G032082P00AtanPositive.lo) = N3.frac (-17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-716843434959 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (-17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10833288258768589484119104680616182684354673360253628380394615495170267687721769670431325515843718220796239389552430657937838888244559943937126429701288196971692031 rfl
  have hInt19 : (-17486346424302065626589322205470663508416657833579805360614459548192855494503636918752603649274591920705973416485339755341947250976388152554343569227595720413136143 : Int) * 1099511627776 ≤ (-716843434959 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15987688656397096181504378446221199869212374395244041886796456062127414116007543676110878084561974040116542156537459121787322485747127985525657570298711803028307968 rfl
  have hBridge20 : (rup (-q11EdgeS005G032082P00AtanPositive.lo)) = N3.frac (-716843434959) 1099511627776 := root129_rup_cert (-716843434959 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P00AtanValue.lo = N3.frac (-716843434961) (1099511627776) := by simp only [q11EdgeS005G032082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G032082P00AtanValue.hi = N3.frac (-716843434959) (1099511627776) := by simp only [q11EdgeS005G032082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-716843434961 : Int) * 1099511627776 = (-716843434961 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G032082P00AtanPositive.hi)) = q11EdgeS005G032082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-716843434959 : Int) * 1099511627776 = (-716843434959 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G032082P00AtanPositive.lo)) = q11EdgeS005G032082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G032082P00 : EV := ⟨⟨((277666012429 : Rat) / 1099511627776), ((277666012431 : Rat) / 1099511627776)⟩, ⟨((-1444736969121 : Rat) / 2199023255552), ((-1444736969119 : Rat) / 2199023255552)⟩, ⟨((-716843434961 : Rat) / 1099511627776), ((-716843434959 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G032082P00AtU_exact : edge q11EdgeS005G032082P00U q11EdgeS005G032082Y = q11EdgeS005G032082P00 := by
  refine q11Edge082_exact q11EdgeS005G032082P00U q11EdgeS005G032082Y q11EdgeS005G032082P00LogArgument q11EdgeS005G032082P00AtanArgument q11EdgeS005G032082P00LogValue q11EdgeS005G032082P00AtanValue q11EdgeS005G032082P00
    q11EdgeS005G032082P00LogArgument_exact q11EdgeS005G032082P00AtanArgument_exact q11EdgeS005G032082P00LogValue_exact q11EdgeS005G032082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P00U = N3.frac (-1877676961759033597569) (5969507650572297845000) := by simp only [q11EdgeS005G032082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (5969507650572297845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1877676961759033597569 : Int) * 1 < (0 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G032082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082P00LogValue.lo = N3.frac (-1444736969121) (1099511627776) := by simp only [q11EdgeS005G032082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082P00LogValue.hi = N3.frac (-1444736969119) (1099511627776) := by simp only [q11EdgeS005G032082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1444736969121 : Int) * (2199023255552 : Int) = (-1444736969121 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.lo) = N3.frac (-1444736969121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1444736969119 : Int) * (2199023255552 : Int) = (-1444736969119 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.hi) = N3.frac (-1444736969119) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082P00AtanValue.lo = N3.frac (-716843434961) (1099511627776) := by simp only [q11EdgeS005G032082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082P00AtanValue.hi = N3.frac (-716843434959) (1099511627776) := by simp only [q11EdgeS005G032082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1444736969119 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3643760224671 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.hi) - (1 : Rat)) = N3.frac (-3643760224671) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1877676961759033597569 : Int) * (-3643760224671 : Int) * (13127086147804065243057293885440000 : Int) = (6841804628038656936841856839424799 : Int) * 5969507650572297845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.hi) - (1 : Rat))) = N3.frac (6841804628038656936841856839424799) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (-716843434961 : Int) * (44784000231318454022438912 : Int) = (-12031747601775236243859375 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082P00AtanValue.lo) = N3.frac (-12031747601775236243859375) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((6841804628038656936841856839424799 : Int) * 44784000231318454022438912 + (-12031747601775236243859375 : Int) * 13127086147804065243057293885440000) * (13127086147804065243057293885440000 : Int) = (3315058771006299689041796839424799 : Int) * 13127086147804065243057293885440000 * 44784000231318454022438912 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P00AtanValue.lo)) = N3.frac (3315058771006299689041796839424799) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1444736969121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3643760224673 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.lo) - (1 : Rat)) = N3.frac (-3643760224673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1877676961759033597569 : Int) * (-3643760224673 : Int) * (13127086147804065243057293885440000 : Int) = (6841804628042412290765374906619937 : Int) * 5969507650572297845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.lo) - (1 : Rat))) = N3.frac (6841804628042412290765374906619937) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (-716843434959 : Int) * (44784000231318454022438912 : Int) = (-12031747601741667553640625 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082P00AtanValue.hi) = N3.frac (-12031747601741667553640625) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((6841804628042412290765374906619937 : Int) * 44784000231318454022438912 + (-12031747601741667553640625 : Int) * 13127086147804065243057293885440000) * (13127086147804065243057293885440000 : Int) = (3315058771019894697442234906619937 : Int) * 13127086147804065243057293885440000 * 44784000231318454022438912 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P00AtanValue.hi)) = N3.frac (3315058771019894697442234906619937) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13127086147804065243057293885440000 : Nat) := by decide +kernel
  have hInt79 : (277666012429 : Int) * 13127086147804065243057293885440000 ≤ (3315058771006299689041796839424799 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3315058771006299689041796839424799 : Int) * 1099511627776 < ((277666012429 : Int)+1) * 13127086147804065243057293885440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P00AtanValue.lo))) = N3.frac (277666012429) 1099511627776 := root129_rdn_cert (277666012429 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13127086147804065243057293885440000 : Nat) := by decide +kernel
  have hInt83 : ((277666012431 : Int)-1) * 13127086147804065243057293885440000 < (3315058771019894697442234906619937 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3315058771019894697442234906619937 : Int) * 1099511627776 ≤ (277666012431 : Int) * 13127086147804065243057293885440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P00AtanValue.hi))) = N3.frac (277666012431) 1099511627776 := root129_rup_cert (277666012431 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082P00.g.lo = N3.frac (277666012429) (1099511627776) := by simp only [q11EdgeS005G032082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (277666012429 : Int) * 1099511627776 = (277666012429 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P00AtanValue.lo))) = q11EdgeS005G032082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082P00.g.hi = N3.frac (277666012431) (1099511627776) := by simp only [q11EdgeS005G032082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (277666012431 : Int) * 1099511627776 = (277666012431 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P00AtanValue.hi))) = q11EdgeS005G032082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082P00.l.lo = N3.frac (-1444736969121) (2199023255552) := by simp only [q11EdgeS005G032082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1444736969121 : Int) * 2199023255552 = (-1444736969121 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.lo) = q11EdgeS005G032082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082P00.l.hi = N3.frac (-1444736969119) (2199023255552) := by simp only [q11EdgeS005G032082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1444736969119 : Int) * 2199023255552 = (-1444736969119 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P00LogValue.hi) = q11EdgeS005G032082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082P00.a.lo = N3.frac (-716843434961) (1099511627776) := by simp only [q11EdgeS005G032082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-716843434961 : Int) * 1099511627776 = (-716843434961 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082P00AtanValue.lo = q11EdgeS005G032082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082P00.a.hi = N3.frac (-716843434959) (1099511627776) := by simp only [q11EdgeS005G032082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-716843434959 : Int) * 1099511627776 = (-716843434959 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082P00AtanValue.hi = q11EdgeS005G032082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082P00_exact : edge (q11EdgeS005G032082X - pinnedEdge 0) q11EdgeS005G032082Y = q11EdgeS005G032082P00 := by
  rw [q11EdgeS005G032082P00U_exact]
  exact q11EdgeS005G032082P00AtU_exact

end Li2Lean.P0.Q11Data
end
