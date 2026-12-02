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

def q11EdgeS005G032082P04U : Rat := ((-4862430787045182520069 : Rat) / 5969507650572297845000)
def q11EdgeS005G032082P04LogArgument : Rat := ((29694408172878070548030443388725785587764761 : Rat) / 35635021590241195227939553323391644025000000)
def q11EdgeS005G032082P04AtanArgument : Rat := ((-4862430787045182520069 : Rat) / 2459913619230000000000)
theorem q11EdgeS005G032082P04U_exact : q11EdgeS005G032082X - pinnedEdge 4 = q11EdgeS005G032082P04U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 32 - (24 : Int) * 5969507650572297845000) * (5969507650572297845000 : Int) = (-4862430787045182520069 : Int) * 5969507650572297845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X - pinnedEdge 4) = N3.frac (-4862430787045182520069) (5969507650572297845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082P04U = N3.frac (-4862430787045182520069) (5969507650572297845000) := by simp only [q11EdgeS005G032082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-4862430787045182520069 : Int) * 5969507650572297845000 = (-4862430787045182520069 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X - pinnedEdge 4) = q11EdgeS005G032082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082P04LogArgument_exact : q11EdgeS005G032082P04U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082P04LogArgument := by
  have hBridge1 : q11EdgeS005G032082P04U = N3.frac (-4862430787045182520069) (5969507650572297845000) := by simp only [q11EdgeS005G032082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4862430787045182520069 : Int) * (-4862430787045182520069 : Int) * (35635021590241195227939553323391644025000000 : Int) = (23643233158804833122237543388725785587764761 : Int) * 5969507650572297845000 * 5969507650572297845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P04U * q11EdgeS005G032082P04U) = N3.frac (23643233158804833122237543388725785587764761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04U ^ 2) = (q11EdgeS005G032082P04U * q11EdgeS005G032082P04U) := pow_two q11EdgeS005G032082P04U
  have hBridge8 : (q11EdgeS005G032082P04U ^ 2) = N3.frac (23643233158804833122237543388725785587764761) (35635021590241195227939553323391644025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23643233158804833122237543388725785587764761 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 35635021590241195227939553323391644025000000) * (35635021590241195227939553323391644025000000 : Int) = (29694408172878070548030443388725785587764761 : Int) * 35635021590241195227939553323391644025000000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082P04U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (29694408172878070548030443388725785587764761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082P04LogArgument = N3.frac (29694408172878070548030443388725785587764761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29694408172878070548030443388725785587764761 : Int) * 35635021590241195227939553323391644025000000 = (29694408172878070548030443388725785587764761 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082P04U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082P04AtanArgument_exact : q11EdgeS005G032082P04U / q11EdgeS005G032082Y = q11EdgeS005G032082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G032082P04U = N3.frac (-4862430787045182520069) (5969507650572297845000) := by simp only [q11EdgeS005G032082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4862430787045182520069 : Int) * 5213543799626461 * (2459913619230000000000 : Int) = (-4862430787045182520069 : Int) * 5969507650572297845000 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P04U / q11EdgeS005G032082Y) = N3.frac (-4862430787045182520069) (2459913619230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082P04AtanArgument = N3.frac (-4862430787045182520069) (2459913619230000000000) := by simp only [q11EdgeS005G032082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4862430787045182520069 : Int) * 2459913619230000000000 = (-4862430787045182520069 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P04U / q11EdgeS005G032082Y) = q11EdgeS005G032082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082P04LogK : Int := 0
def q11EdgeS005G032082P04LogDown : Rat := ((458107580815 : Rat) / 549755813888)
def q11EdgeS005G032082P04LogUp : Rat := ((916215161631 : Rat) / 1099511627776)
def q11EdgeS005G032082P04LogY : Rat := ((-91648233073 : Rat) / 1007863394703)
theorem q11EdgeS005G032082P04LogK_exact : logRed q11EdgeS005G032082P04LogArgument = q11EdgeS005G032082P04LogK := by
  have hBridge1 : q11EdgeS005G032082P04LogArgument = N3.frac (29694408172878070548030443388725785587764761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35635021590241195227939553323391644025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3435446559116407687659177632660108836923159 : Int) * 29694408172878070548030443388725785587764761 + (2862733003379151999086043947431412607015181 : Int) * 35635021590241195227939553323391644025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082P04LogArgument.num = (29694408172878070548030443388725785587764761 : Int) ∧ q11EdgeS005G032082P04LogArgument.den = (35635021590241195227939553323391644025000000 : Nat) := N3.canonical hInt2 (-3435446559116407687659177632660108836923159) (2862733003379151999086043947431412607015181) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 29694408172878070548030443388725785587764761 := by decide +kernel
  have hInt6 : (29694408172878070548030443388725785587764761 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 29694408172878070548030443388725785587764761 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35635021590241195227939553323391644025000000 := by decide +kernel
  have hInt9 : (35635021590241195227939553323391644025000000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 35635021590241195227939553323391644025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29694408172878070548030443388725785587764761 : Int) * 1 * (35635021590241195227939553323391644025000000 : Int) = (29694408172878070548030443388725785587764761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P04LogArgument / pow2z (0 : Int)) = N3.frac (29694408172878070548030443388725785587764761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (29694408172878070548030443388725785587764761 : Int) * 3 ≤ (4 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G032082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 35635021590241195227939553323391644025000000 ≤ (29694408172878070548030443388725785587764761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 29694408172878070548030443388725785587764761 : Int) - (Nat.log2 35635021590241195227939553323391644025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G032082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G032082P04LogDown_exact : rdn (q11EdgeS005G032082P04LogArgument / pow2z q11EdgeS005G032082P04LogK) = q11EdgeS005G032082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G032082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G032082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P04LogArgument = N3.frac (29694408172878070548030443388725785587764761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29694408172878070548030443388725785587764761 : Int) * 1 * (35635021590241195227939553323391644025000000 : Int) = (29694408172878070548030443388725785587764761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P04LogArgument / pow2z q11EdgeS005G032082P04LogK) = N3.frac (29694408172878070548030443388725785587764761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35635021590241195227939553323391644025000000 : Nat) := by decide +kernel
  have hInt17 : (916215161630 : Int) * 35635021590241195227939553323391644025000000 ≤ (29694408172878070548030443388725785587764761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (29694408172878070548030443388725785587764761 : Int) * 1099511627776 < ((916215161630 : Int)+1) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G032082P04LogArgument / pow2z q11EdgeS005G032082P04LogK)) = N3.frac (916215161630) 1099511627776 := root129_rdn_cert (916215161630 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082P04LogDown = N3.frac (458107580815) (549755813888) := by simp only [q11EdgeS005G032082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (916215161630 : Int) * 549755813888 = (458107580815 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G032082P04LogArgument / pow2z q11EdgeS005G032082P04LogK)) = q11EdgeS005G032082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082P04LogUp_exact : rup (q11EdgeS005G032082P04LogArgument / pow2z q11EdgeS005G032082P04LogK) = q11EdgeS005G032082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G032082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G032082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P04LogArgument = N3.frac (29694408172878070548030443388725785587764761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29694408172878070548030443388725785587764761 : Int) * 1 * (35635021590241195227939553323391644025000000 : Int) = (29694408172878070548030443388725785587764761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P04LogArgument / pow2z q11EdgeS005G032082P04LogK) = N3.frac (29694408172878070548030443388725785587764761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35635021590241195227939553323391644025000000 : Nat) := by decide +kernel
  have hInt17 : ((916215161631 : Int)-1) * 35635021590241195227939553323391644025000000 < (29694408172878070548030443388725785587764761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (29694408172878070548030443388725785587764761 : Int) * 1099511627776 ≤ (916215161631 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G032082P04LogArgument / pow2z q11EdgeS005G032082P04LogK)) = N3.frac (916215161631) 1099511627776 := root129_rup_cert (916215161631 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082P04LogUp = N3.frac (916215161631) (1099511627776) := by simp only [q11EdgeS005G032082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (916215161631 : Int) * 1099511627776 = (916215161631 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G032082P04LogArgument / pow2z q11EdgeS005G032082P04LogK)) = q11EdgeS005G032082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082P04LogY_exact : logCoordinate q11EdgeS005G032082P04LogDown = q11EdgeS005G032082P04LogY := by
  have hBridge1 : q11EdgeS005G032082P04LogDown = N3.frac (458107580815) (549755813888) := by simp only [q11EdgeS005G032082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((458107580815 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-91648233073 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082P04LogDown - (1 : Rat)) = N3.frac (-91648233073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((458107580815 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1007863394703 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P04LogDown + (1 : Rat)) = N3.frac (1007863394703) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-91648233073 : Int) * 549755813888 * (1007863394703 : Int) = (-91648233073 : Int) * 549755813888 * (1007863394703 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082P04LogDown - (1 : Rat)) / (q11EdgeS005G032082P04LogDown + (1 : Rat))) = N3.frac (-91648233073) (1007863394703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082P04LogDown = ((q11EdgeS005G032082P04LogDown - (1 : Rat)) / (q11EdgeS005G032082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082P04LogDown = N3.frac (-91648233073) (1007863394703) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-91648233073 : Int) * 1007863394703 = (-91648233073 : Int) * 1007863394703 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082P04LogDown = q11EdgeS005G032082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082P04LogH0 : Rat := ((139173818846435615668806546581770408644365756079942773707350726075280425554767561425770110424493489214331457498053128269956 : Rat) / 138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955)
def q11EdgeS005G032082P04LogH1 : Rat := ((45771345840304129299035228045222360593636252733506257131046936354723412798665314440519870438183769 : Rat) / 136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995)
def q11EdgeS005G032082P04LogH2 : Rat := ((27061604909509973294442624735821090201662394189916455940928563538419154976 : Rat) / 134508431074217564015955800793679556526142285177800125356415637119115660555)
def q11EdgeS005G032082P04LogH3 : Rat := ((3807860581418445667534658790153497769954457536637 : Rat) / 26483547484271821168538209902364583346126606850479)
def q11EdgeS005G032082P04LogH4 : Rat := ((416639608660497527120380 : Rat) / 3724558282068268951013433)
def q11EdgeS005G032082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P04LogP1 : Rat := ((8399398625402931023329 : Rat) / 1015788622382255168458209)
def q11EdgeS005G032082P04LogP2 : Rat := ((70549897268420647191801244454810955142242241 : Rat) / 1031826525361239785787202983209009740758179487681)
def q11EdgeS005G032082P04LogP3 : Rat := ((592576710138690382246546037115652956823638823325022205921740240289 : Rat) / 1048117644734162836487967278911788752151758066320520457322719250278823329)
def q11EdgeS005G032082P04LogP4 : Rat := ((4977288004584707096159477920382905380232375961549782888973376463694291961333165124702081 : Rat) / 1064665978439049210851602270103956037426577526602278539138065397605591300607914161420223630757761)
def q11EdgeS005G032082P04LogP5 : Rat := ((41806226023943286228600134099101301368471185684299510360695820306993014889123044591116683408841368393585847649 : Rat) / 1081475587535857581821079183609894248688994529056671131380801632027584897636326796448011638982781304558419147984730910049)
def q11EdgeS005G032082P04LogP6 : Rat := ((351147157398793480859836341202756089509745010248458714355826503967973011921094422618568439667277246156972396215526305058023458803521 : Rat) / 1098550597203088781523246067924287600422276903373566345705659646063898151422259834395564788242461060483724286597722804167208517312508948794642241)
theorem q11EdgeS005G032082P04LogH6_exact : hsum (q11EdgeS005G032082P04LogY ^ 2) 6 0 = q11EdgeS005G032082P04LogH6 := by
  have hBridge1 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge8 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082P04LogH5_exact : hsum (q11EdgeS005G032082P04LogY ^ 2) 5 1 = q11EdgeS005G032082P04LogH5 := by
  have hBridge1 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge8 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8399398625402931023329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1015788622382255168458209 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH6)) = q11EdgeS005G032082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P04LogY ^ 2) 5 0 q11EdgeS005G032082P04LogH6 q11EdgeS005G032082P04LogH5 q11EdgeS005G032082P04LogH6_exact hBridge32
theorem q11EdgeS005G032082P04LogH4_exact : hsum (q11EdgeS005G032082P04LogY ^ 2) 4 2 = q11EdgeS005G032082P04LogH4 := by
  have hBridge1 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge8 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P04LogH4 = N3.frac (416639608660497527120380) (3724558282068268951013433) := by simp only [q11EdgeS005G032082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11173674846204806853040299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8399398625402931023329 : Int) * (1 : Int) * (11173674846204806853040299 : Int) = (8399398625402931023329 : Int) * 1015788622382255168458209 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH5) = N3.frac (8399398625402931023329) (11173674846204806853040299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11173674846204806853040299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3724558282068268951013433 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11173674846204806853040299 + (8399398625402931023329 : Int) * 9) * (3724558282068268951013433 : Int) = (416639608660497527120380 : Int) * 9 * 11173674846204806853040299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH5)) = N3.frac (416639608660497527120380) (3724558282068268951013433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3724558282068268951013433 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3724558282068268951013433 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (416639608660497527120380 : Int) * 3724558282068268951013433 = (416639608660497527120380 : Int) * 3724558282068268951013433 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH5)) = q11EdgeS005G032082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P04LogY ^ 2) 4 1 q11EdgeS005G032082P04LogH5 q11EdgeS005G032082P04LogH4 q11EdgeS005G032082P04LogH5_exact hBridge32
theorem q11EdgeS005G032082P04LogH3_exact : hsum (q11EdgeS005G032082P04LogY ^ 2) 3 3 = q11EdgeS005G032082P04LogH3 := by
  have hBridge1 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge8 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P04LogH3 = N3.frac (3807860581418445667534658790153497769954457536637) (26483547484271821168538209902364583346126606850479) := by simp only [q11EdgeS005G032082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P04LogH4 = N3.frac (416639608660497527120380) (3724558282068268951013433) := by simp only [q11EdgeS005G032082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3724558282068268951013433 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3783363926324545881219744271766369049446658121497 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8399398625402931023329 : Int) * (416639608660497527120380 : Int) * (3783363926324545881219744271766369049446658121497 : Int) = (3499522156271398044987788341018388643971345020 : Int) * 1015788622382255168458209 * 3724558282068268951013433 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH4) = N3.frac (3499522156271398044987788341018388643971345020) (3783363926324545881219744271766369049446658121497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3783363926324545881219744271766369049446658121497 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26483547484271821168538209902364583346126606850479 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3783363926324545881219744271766369049446658121497 + (3499522156271398044987788341018388643971345020 : Int) * 7) * (26483547484271821168538209902364583346126606850479 : Int) = (3807860581418445667534658790153497769954457536637 : Int) * 7 * 3783363926324545881219744271766369049446658121497 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH4)) = N3.frac (3807860581418445667534658790153497769954457536637) (26483547484271821168538209902364583346126606850479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26483547484271821168538209902364583346126606850479 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26483547484271821168538209902364583346126606850479 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3807860581418445667534658790153497769954457536637 : Int) * 26483547484271821168538209902364583346126606850479 = (3807860581418445667534658790153497769954457536637 : Int) * 26483547484271821168538209902364583346126606850479 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH4)) = q11EdgeS005G032082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P04LogY ^ 2) 3 2 q11EdgeS005G032082P04LogH4 q11EdgeS005G032082P04LogH3 q11EdgeS005G032082P04LogH4_exact hBridge32
theorem q11EdgeS005G032082P04LogH2_exact : hsum (q11EdgeS005G032082P04LogY ^ 2) 2 4 = q11EdgeS005G032082P04LogH2 := by
  have hBridge1 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge8 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P04LogH2 = N3.frac (27061604909509973294442624735821090201662394189916455940928563538419154976) (134508431074217564015955800793679556526142285177800125356415637119115660555) := by simp only [q11EdgeS005G032082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P04LogH3 = N3.frac (3807860581418445667534658790153497769954457536637) (26483547484271821168538209902364583346126606850479) := by simp only [q11EdgeS005G032082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26483547484271821168538209902364583346126606850479 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26901686214843512803191160158735911305228457035560025071283127423823132111 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8399398625402931023329 : Int) * (3807860581418445667534658790153497769954457536637 : Int) * (26901686214843512803191160158735911305228457035560025071283127423823132111 : Int) = (31983738933292098250292915417035779286787430871286173929087222919204573 : Int) * 1015788622382255168458209 * 26483547484271821168538209902364583346126606850479 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH3) = N3.frac (31983738933292098250292915417035779286787430871286173929087222919204573) (26901686214843512803191160158735911305228457035560025071283127423823132111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26901686214843512803191160158735911305228457035560025071283127423823132111 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (134508431074217564015955800793679556526142285177800125356415637119115660555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 26901686214843512803191160158735911305228457035560025071283127423823132111 + (31983738933292098250292915417035779286787430871286173929087222919204573 : Int) * 5) * (134508431074217564015955800793679556526142285177800125356415637119115660555 : Int) = (27061604909509973294442624735821090201662394189916455940928563538419154976 : Int) * 5 * 26901686214843512803191160158735911305228457035560025071283127423823132111 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH3)) = N3.frac (27061604909509973294442624735821090201662394189916455940928563538419154976) (134508431074217564015955800793679556526142285177800125356415637119115660555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134508431074217564015955800793679556526142285177800125356415637119115660555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (134508431074217564015955800793679556526142285177800125356415637119115660555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27061604909509973294442624735821090201662394189916455940928563538419154976 : Int) * 134508431074217564015955800793679556526142285177800125356415637119115660555 = (27061604909509973294442624735821090201662394189916455940928563538419154976 : Int) * 134508431074217564015955800793679556526142285177800125356415637119115660555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH3)) = q11EdgeS005G032082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P04LogY ^ 2) 2 3 q11EdgeS005G032082P04LogH3 q11EdgeS005G032082P04LogH2 q11EdgeS005G032082P04LogH3_exact hBridge32
theorem q11EdgeS005G032082P04LogH1_exact : hsum (q11EdgeS005G032082P04LogY ^ 2) 1 5 = q11EdgeS005G032082P04LogH1 := by
  have hBridge1 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge8 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P04LogH1 = N3.frac (45771345840304129299035228045222360593636252733506257131046936354723412798665314440519870438183769) (136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995) := by simp only [q11EdgeS005G032082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P04LogH2 = N3.frac (27061604909509973294442624735821090201662394189916455940928563538419154976) (134508431074217564015955800793679556526142285177800125356415637119115660555) := by simp only [q11EdgeS005G032082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (134508431074217564015955800793679556526142285177800125356415637119115660555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8399398625402931023329 : Int) * (27061604909509973294442624735821090201662394189916455940928563538419154976 : Int) * (136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 : Int) = (227301207078135279272242046330907881499325206631008512363027679373118272660097535321415122435104 : Int) * 1015788622382255168458209 * 134508431074217564015955800793679556526142285177800125356415637119115660555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH2) = N3.frac (227301207078135279272242046330907881499325206631008512363027679373118272660097535321415122435104) (136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 + (227301207078135279272242046330907881499325206631008512363027679373118272660097535321415122435104 : Int) * 3) * (136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 : Int) = (45771345840304129299035228045222360593636252733506257131046936354723412798665314440519870438183769 : Int) * 3 * 136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH2)) = N3.frac (45771345840304129299035228045222360593636252733506257131046936354723412798665314440519870438183769) (136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45771345840304129299035228045222360593636252733506257131046936354723412798665314440519870438183769 : Int) * 136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 = (45771345840304129299035228045222360593636252733506257131046936354723412798665314440519870438183769 : Int) * 136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH2)) = q11EdgeS005G032082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P04LogY ^ 2) 1 4 q11EdgeS005G032082P04LogH2 q11EdgeS005G032082P04LogH1 q11EdgeS005G032082P04LogH2_exact hBridge32
theorem q11EdgeS005G032082P04LogH0_exact : hsum (q11EdgeS005G032082P04LogY ^ 2) 0 6 = q11EdgeS005G032082P04LogH0 := by
  have hBridge1 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge8 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P04LogH0 = N3.frac (139173818846435615668806546581770408644365756079942773707350726075280425554767561425770110424493489214331457498053128269956) (138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955) := by simp only [q11EdgeS005G032082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P04LogH1 = N3.frac (45771345840304129299035228045222360593636252733506257131046936354723412798665314440519870438183769) (136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995) := by simp only [q11EdgeS005G032082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8399398625402931023329 : Int) * (45771345840304129299035228045222360593636252733506257131046936354723412798665314440519870438183769 : Int) * (138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 : Int) = (384451779333892668434718018500646729278124851003311846814516631740363691438955881608616755036555129334333506679328147001 : Int) * 1015788622382255168458209 * 136632133899677982059288957996674358136410782580625745856051726026050883578015650715595365947245995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH1) = N3.frac (384451779333892668434718018500646729278124851003311846814516631740363691438955881608616755036555129334333506679328147001) (138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 + (384451779333892668434718018500646729278124851003311846814516631740363691438955881608616755036555129334333506679328147001 : Int) * 1) * (138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 : Int) = (139173818846435615668806546581770408644365756079942773707350726075280425554767561425770110424493489214331457498053128269956 : Int) * 1 * 138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH1)) = N3.frac (139173818846435615668806546581770408644365756079942773707350726075280425554767561425770110424493489214331457498053128269956) (138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (139173818846435615668806546581770408644365756079942773707350726075280425554767561425770110424493489214331457498053128269956 : Int) * 138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 = (139173818846435615668806546581770408644365756079942773707350726075280425554767561425770110424493489214331457498053128269956 : Int) * 138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P04LogY ^ 2) * q11EdgeS005G032082P04LogH1)) = q11EdgeS005G032082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P04LogY ^ 2) 0 5 q11EdgeS005G032082P04LogH1 q11EdgeS005G032082P04LogH0 q11EdgeS005G032082P04LogH1_exact hBridge32
theorem q11EdgeS005G032082P04LogP0_exact : (q11EdgeS005G032082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P04LogP0 := by
  have hBridge1 : q11EdgeS005G032082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082P04LogP1_exact : (q11EdgeS005G032082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P04LogP1 := by
  have hBridge1 : q11EdgeS005G032082P04LogP1 = N3.frac (8399398625402931023329) (1015788622382255168458209) := by simp only [q11EdgeS005G032082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge10 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8399398625402931023329 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1 * 1015788622382255168458209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P04LogP0 * (q11EdgeS005G032082P04LogY ^ 2)) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8399398625402931023329 : Int) * 1015788622382255168458209 = (8399398625402931023329 : Int) * 1015788622382255168458209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P04LogP0 * (q11EdgeS005G032082P04LogY ^ 2)) = q11EdgeS005G032082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P04LogY ^ 2) 0 q11EdgeS005G032082P04LogP0 q11EdgeS005G032082P04LogP1 q11EdgeS005G032082P04LogP0_exact hBridge19
theorem q11EdgeS005G032082P04LogP2_exact : (q11EdgeS005G032082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P04LogP2 := by
  have hBridge1 : q11EdgeS005G032082P04LogP2 = N3.frac (70549897268420647191801244454810955142242241) (1031826525361239785787202983209009740758179487681) := by simp only [q11EdgeS005G032082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P04LogP1 = N3.frac (8399398625402931023329) (1015788622382255168458209) := by simp only [q11EdgeS005G032082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge10 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge9.trans hBridge8
  have hInt11 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1031826525361239785787202983209009740758179487681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8399398625402931023329 : Int) * (8399398625402931023329 : Int) * (1031826525361239785787202983209009740758179487681 : Int) = (70549897268420647191801244454810955142242241 : Int) * 1015788622382255168458209 * 1015788622382255168458209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P04LogP1 * (q11EdgeS005G032082P04LogY ^ 2)) = N3.frac (70549897268420647191801244454810955142242241) (1031826525361239785787202983209009740758179487681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1031826525361239785787202983209009740758179487681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1031826525361239785787202983209009740758179487681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (70549897268420647191801244454810955142242241 : Int) * 1031826525361239785787202983209009740758179487681 = (70549897268420647191801244454810955142242241 : Int) * 1031826525361239785787202983209009740758179487681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P04LogP1 * (q11EdgeS005G032082P04LogY ^ 2)) = q11EdgeS005G032082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P04LogY ^ 2) 1 q11EdgeS005G032082P04LogP1 q11EdgeS005G032082P04LogP2 q11EdgeS005G032082P04LogP1_exact hBridge19
theorem q11EdgeS005G032082P04LogP3_exact : (q11EdgeS005G032082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P04LogP3 := by
  have hBridge1 : q11EdgeS005G032082P04LogP3 = N3.frac (592576710138690382246546037115652956823638823325022205921740240289) (1048117644734162836487967278911788752151758066320520457322719250278823329) := by simp only [q11EdgeS005G032082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P04LogP2 = N3.frac (70549897268420647191801244454810955142242241) (1031826525361239785787202983209009740758179487681) := by simp only [q11EdgeS005G032082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge10 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge9.trans hBridge8
  have hInt11 : (1031826525361239785787202983209009740758179487681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1048117644734162836487967278911788752151758066320520457322719250278823329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (70549897268420647191801244454810955142242241 : Int) * (8399398625402931023329 : Int) * (1048117644734162836487967278911788752151758066320520457322719250278823329 : Int) = (592576710138690382246546037115652956823638823325022205921740240289 : Int) * 1031826525361239785787202983209009740758179487681 * 1015788622382255168458209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P04LogP2 * (q11EdgeS005G032082P04LogY ^ 2)) = N3.frac (592576710138690382246546037115652956823638823325022205921740240289) (1048117644734162836487967278911788752151758066320520457322719250278823329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1048117644734162836487967278911788752151758066320520457322719250278823329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1048117644734162836487967278911788752151758066320520457322719250278823329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (592576710138690382246546037115652956823638823325022205921740240289 : Int) * 1048117644734162836487967278911788752151758066320520457322719250278823329 = (592576710138690382246546037115652956823638823325022205921740240289 : Int) * 1048117644734162836487967278911788752151758066320520457322719250278823329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P04LogP2 * (q11EdgeS005G032082P04LogY ^ 2)) = q11EdgeS005G032082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P04LogY ^ 2) 2 q11EdgeS005G032082P04LogP2 q11EdgeS005G032082P04LogP3 q11EdgeS005G032082P04LogP2_exact hBridge19
theorem q11EdgeS005G032082P04LogP4_exact : (q11EdgeS005G032082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P04LogP4 := by
  have hBridge1 : q11EdgeS005G032082P04LogP4 = N3.frac (4977288004584707096159477920382905380232375961549782888973376463694291961333165124702081) (1064665978439049210851602270103956037426577526602278539138065397605591300607914161420223630757761) := by simp only [q11EdgeS005G032082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P04LogP3 = N3.frac (592576710138690382246546037115652956823638823325022205921740240289) (1048117644734162836487967278911788752151758066320520457322719250278823329) := by simp only [q11EdgeS005G032082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge10 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge9.trans hBridge8
  have hInt11 : (1048117644734162836487967278911788752151758066320520457322719250278823329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1064665978439049210851602270103956037426577526602278539138065397605591300607914161420223630757761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (592576710138690382246546037115652956823638823325022205921740240289 : Int) * (8399398625402931023329 : Int) * (1064665978439049210851602270103956037426577526602278539138065397605591300607914161420223630757761 : Int) = (4977288004584707096159477920382905380232375961549782888973376463694291961333165124702081 : Int) * 1048117644734162836487967278911788752151758066320520457322719250278823329 * 1015788622382255168458209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P04LogP3 * (q11EdgeS005G032082P04LogY ^ 2)) = N3.frac (4977288004584707096159477920382905380232375961549782888973376463694291961333165124702081) (1064665978439049210851602270103956037426577526602278539138065397605591300607914161420223630757761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1064665978439049210851602270103956037426577526602278539138065397605591300607914161420223630757761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1064665978439049210851602270103956037426577526602278539138065397605591300607914161420223630757761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4977288004584707096159477920382905380232375961549782888973376463694291961333165124702081 : Int) * 1064665978439049210851602270103956037426577526602278539138065397605591300607914161420223630757761 = (4977288004584707096159477920382905380232375961549782888973376463694291961333165124702081 : Int) * 1064665978439049210851602270103956037426577526602278539138065397605591300607914161420223630757761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P04LogP3 * (q11EdgeS005G032082P04LogY ^ 2)) = q11EdgeS005G032082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P04LogY ^ 2) 3 q11EdgeS005G032082P04LogP3 q11EdgeS005G032082P04LogP4 q11EdgeS005G032082P04LogP3_exact hBridge19
theorem q11EdgeS005G032082P04LogP5_exact : (q11EdgeS005G032082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P04LogP5 := by
  have hBridge1 : q11EdgeS005G032082P04LogP5 = N3.frac (41806226023943286228600134099101301368471185684299510360695820306993014889123044591116683408841368393585847649) (1081475587535857581821079183609894248688994529056671131380801632027584897636326796448011638982781304558419147984730910049) := by simp only [q11EdgeS005G032082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P04LogP4 = N3.frac (4977288004584707096159477920382905380232375961549782888973376463694291961333165124702081) (1064665978439049210851602270103956037426577526602278539138065397605591300607914161420223630757761) := by simp only [q11EdgeS005G032082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge10 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge9.trans hBridge8
  have hInt11 : (1064665978439049210851602270103956037426577526602278539138065397605591300607914161420223630757761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1081475587535857581821079183609894248688994529056671131380801632027584897636326796448011638982781304558419147984730910049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4977288004584707096159477920382905380232375961549782888973376463694291961333165124702081 : Int) * (8399398625402931023329 : Int) * (1081475587535857581821079183609894248688994529056671131380801632027584897636326796448011638982781304558419147984730910049 : Int) = (41806226023943286228600134099101301368471185684299510360695820306993014889123044591116683408841368393585847649 : Int) * 1064665978439049210851602270103956037426577526602278539138065397605591300607914161420223630757761 * 1015788622382255168458209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P04LogP4 * (q11EdgeS005G032082P04LogY ^ 2)) = N3.frac (41806226023943286228600134099101301368471185684299510360695820306993014889123044591116683408841368393585847649) (1081475587535857581821079183609894248688994529056671131380801632027584897636326796448011638982781304558419147984730910049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1081475587535857581821079183609894248688994529056671131380801632027584897636326796448011638982781304558419147984730910049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1081475587535857581821079183609894248688994529056671131380801632027584897636326796448011638982781304558419147984730910049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41806226023943286228600134099101301368471185684299510360695820306993014889123044591116683408841368393585847649 : Int) * 1081475587535857581821079183609894248688994529056671131380801632027584897636326796448011638982781304558419147984730910049 = (41806226023943286228600134099101301368471185684299510360695820306993014889123044591116683408841368393585847649 : Int) * 1081475587535857581821079183609894248688994529056671131380801632027584897636326796448011638982781304558419147984730910049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P04LogP4 * (q11EdgeS005G032082P04LogY ^ 2)) = q11EdgeS005G032082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P04LogY ^ 2) 4 q11EdgeS005G032082P04LogP4 q11EdgeS005G032082P04LogP5 q11EdgeS005G032082P04LogP4_exact hBridge19
theorem q11EdgeS005G032082P04LogP6_exact : (q11EdgeS005G032082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P04LogP6 := by
  have hBridge1 : q11EdgeS005G032082P04LogP6 = N3.frac (351147157398793480859836341202756089509745010248458714355826503967973011921094422618568439667277246156972396215526305058023458803521) (1098550597203088781523246067924287600422276903373566345705659646063898151422259834395564788242461060483724286597722804167208517312508948794642241) := by simp only [q11EdgeS005G032082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P04LogP5 = N3.frac (41806226023943286228600134099101301368471185684299510360695820306993014889123044591116683408841368393585847649) (1081475587535857581821079183609894248688994529056671131380801632027584897636326796448011638982781304558419147984730910049) := by simp only [q11EdgeS005G032082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge10 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge9.trans hBridge8
  have hInt11 : (1081475587535857581821079183609894248688994529056671131380801632027584897636326796448011638982781304558419147984730910049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1098550597203088781523246067924287600422276903373566345705659646063898151422259834395564788242461060483724286597722804167208517312508948794642241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41806226023943286228600134099101301368471185684299510360695820306993014889123044591116683408841368393585847649 : Int) * (8399398625402931023329 : Int) * (1098550597203088781523246067924287600422276903373566345705659646063898151422259834395564788242461060483724286597722804167208517312508948794642241 : Int) = (351147157398793480859836341202756089509745010248458714355826503967973011921094422618568439667277246156972396215526305058023458803521 : Int) * 1081475587535857581821079183609894248688994529056671131380801632027584897636326796448011638982781304558419147984730910049 * 1015788622382255168458209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P04LogP5 * (q11EdgeS005G032082P04LogY ^ 2)) = N3.frac (351147157398793480859836341202756089509745010248458714355826503967973011921094422618568439667277246156972396215526305058023458803521) (1098550597203088781523246067924287600422276903373566345705659646063898151422259834395564788242461060483724286597722804167208517312508948794642241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1098550597203088781523246067924287600422276903373566345705659646063898151422259834395564788242461060483724286597722804167208517312508948794642241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1098550597203088781523246067924287600422276903373566345705659646063898151422259834395564788242461060483724286597722804167208517312508948794642241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (351147157398793480859836341202756089509745010248458714355826503967973011921094422618568439667277246156972396215526305058023458803521 : Int) * 1098550597203088781523246067924287600422276903373566345705659646063898151422259834395564788242461060483724286597722804167208517312508948794642241 = (351147157398793480859836341202756089509745010248458714355826503967973011921094422618568439667277246156972396215526305058023458803521 : Int) * 1098550597203088781523246067924287600422276903373566345705659646063898151422259834395564788242461060483724286597722804167208517312508948794642241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P04LogP5 * (q11EdgeS005G032082P04LogY ^ 2)) = q11EdgeS005G032082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P04LogY ^ 2) 5 q11EdgeS005G032082P04LogP5 q11EdgeS005G032082P04LogP6 q11EdgeS005G032082P04LogP5_exact hBridge19
def q11EdgeS005G032082P04LogPositive : QI := ⟨((-25064763351 : Rat) / 137438953472), ((-100259053403 : Rat) / 549755813888)⟩
theorem q11EdgeS005G032082P04LogPositive_exact : logPos q11EdgeS005G032082P04LogArgument q11EdgeS005G032082P04LogK = q11EdgeS005G032082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082P04LogArgument q11EdgeS005G032082P04LogK q11EdgeS005G032082P04LogDown q11EdgeS005G032082P04LogUp q11EdgeS005G032082P04LogY q11EdgeS005G032082P04LogH0 q11EdgeS005G032082P04LogP6 q11EdgeS005G032082P04LogPositive
    q11EdgeS005G032082P04LogDown_exact q11EdgeS005G032082P04LogUp_exact q11EdgeS005G032082P04LogY_exact q11EdgeS005G032082P04LogH0_exact q11EdgeS005G032082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P04LogDown = N3.frac (458107580815) (549755813888) := by simp only [q11EdgeS005G032082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P04LogUp = N3.frac (916215161631) (1099511627776) := by simp only [q11EdgeS005G032082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P04LogY = N3.frac (-91648233073) (1007863394703) := by simp only [q11EdgeS005G032082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082P04LogH0 = N3.frac (139173818846435615668806546581770408644365756079942773707350726075280425554767561425770110424493489214331457498053128269956) (138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955) := by simp only [q11EdgeS005G032082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P04LogP6 = N3.frac (351147157398793480859836341202756089509745010248458714355826503967973011921094422618568439667277246156972396215526305058023458803521) (1098550597203088781523246067924287600422276903373566345705659646063898151422259834395564788242461060483724286597722804167208517312508948794642241) := by simp only [q11EdgeS005G032082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (458107580815 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1007863394703 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-91648233073 : Int) * 1 < (0 : Int) * 1007863394703 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G032082P04LogY) = N3.frac (91648233073) (1007863394703) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91648233073) (1007863394703))
  have hInt18 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-91648233073 : Int) * (139173818846435615668806546581770408644365756079942773707350726075280425554767561425770110424493489214331457498053128269956 : Int) * (139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365 : Int) = (-12755034587297611300103033156874325864413286781474462145233375636703078985077962795888823268700926267486061068657366543421692751454788 : Int) * 1007863394703 * 138789367067101723000371828563269761915087631228939461860536209443540061863328605544161493669456934084997123991373800122955 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogH0) = N3.frac (-12755034587297611300103033156874325864413286781474462145233375636703078985077962795888823268700926267486061068657366543421692751454788) (139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-12755034587297611300103033156874325864413286781474462145233375636703078985077962795888823268700926267486061068657366543421692751454788 : Int) * (139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365 : Int) = (-25510069174595222600206066313748651728826573562948924290466751273406157970155925591777646537401852534972122137314733086843385502909576 : Int) * 1 * 139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogH0)) = N3.frac (-25510069174595222600206066313748651728826573562948924290466751273406157970155925591777646537401852534972122137314733086843385502909576) (139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1098550597203088781523246067924287600422276903373566345705659646063898151422259834395564788242461060483724286597722804167208517312508948794642241 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1107188934150113036463114685326169021744486016138753290138700596921877862945685124293640529605020145466415766770667791557359251093840615458234129032659449423 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (91648233073 : Int) * (351147157398793480859836341202756089509745010248458714355826503967973011921094422618568439667277246156972396215526305058023458803521 : Int) * (1107188934150113036463114685326169021744486016138753290138700596921877862945685124293640529605020145466415766770667791557359251093840615458234129032659449423 : Int) = (32182016524206041342835245443185743241359161004049517892300718491207549923918269129386923336228563627103799712387857947320232741126706321050033 : Int) * 1007863394703 * 1098550597203088781523246067924287600422276903373566345705659646063898151422259834395564788242461060483724286597722804167208517312508948794642241 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G032082P04LogY) * q11EdgeS005G032082P04LogP6) = N3.frac (32182016524206041342835245443185743241359161004049517892300718491207549923918269129386923336228563627103799712387857947320232741126706321050033) (1107188934150113036463114685326169021744486016138753290138700596921877862945685124293640529605020145466415766770667791557359251093840615458234129032659449423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1007863394703 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-91648233073 : Int) * (-91648233073 : Int) * (1015788622382255168458209 : Int) = (8399398625402931023329 : Int) * 1007863394703 * 1007863394703 := by decide +kernel
  have hBridge37 : (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) = N3.frac (8399398625402931023329) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G032082P04LogY ^ 2) = (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogY) := pow_two q11EdgeS005G032082P04LogY
  have hBridge39 : (q11EdgeS005G032082P04LogY ^ 2) = N3.frac (8399398625402931023329) (1015788622382255168458209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1015788622382255168458209 - (8399398625402931023329 : Int) * 1) * (1015788622382255168458209 : Int) = (1007389223756852237434880 : Int) * 1 * 1015788622382255168458209 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G032082P04LogY ^ 2)) = N3.frac (1007389223756852237434880) (1015788622382255168458209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1107188934150113036463114685326169021744486016138753290138700596921877862945685124293640529605020145466415766770667791557359251093840615458234129032659449423 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1015788622382255168458209 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1098033760517874632326645566805429366028245117802505854823782355532189067954029286263118525146876373001678926067940412388368657846987597894651205469454991360 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1007389223756852237434880 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (32182016524206041342835245443185743241359161004049517892300718491207549923918269129386923336228563627103799712387857947320232741126706321050033 : Int) * 1015788622382255168458209 * (1098033760517874632326645566805429366028245117802505854823782355532189067954029286263118525146876373001678926067940412388368657846987597894651205469454991360 : Int) = (32182016524206041342835245443185743241359161004049517892300718491207549923918269129386923336228563627103799712387857947320232741126706321050033 : Int) * 1107188934150113036463114685326169021744486016138753290138700596921877862945685124293640529605020145466415766770667791557359251093840615458234129032659449423 * (1007389223756852237434880 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G032082P04LogY) * q11EdgeS005G032082P04LogP6) / ((1 : Rat) - (q11EdgeS005G032082P04LogY ^ 2))) = N3.frac (32182016524206041342835245443185743241359161004049517892300718491207549923918269129386923336228563627103799712387857947320232741126706321050033) (1098033760517874632326645566805429366028245117802505854823782355532189067954029286263118525146876373001678926067940412388368657846987597894651205469454991360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1098033760517874632326645566805429366028245117802505854823782355532189067954029286263118525146876373001678926067940412388368657846987597894651205469454991360 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (549016880258937316163322783402714683014122558901252927411891177766094533977014643131559262573438186500839463033970206194184328923493798947325602734727495680 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (32182016524206041342835245443185743241359161004049517892300718491207549923918269129386923336228563627103799712387857947320232741126706321050033 : Int) * (549016880258937316163322783402714683014122558901252927411891177766094533977014643131559262573438186500839463033970206194184328923493798947325602734727495680 : Int) = (32182016524206041342835245443185743241359161004049517892300718491207549923918269129386923336228563627103799712387857947320232741126706321050033 : Int) * 1 * 1098033760517874632326645566805429366028245117802505854823782355532189067954029286263118525146876373001678926067940412388368657846987597894651205469454991360 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G032082P04LogY) * q11EdgeS005G032082P04LogP6) / ((1 : Rat) - (q11EdgeS005G032082P04LogY ^ 2)))) = N3.frac (32182016524206041342835245443185743241359161004049517892300718491207549923918269129386923336228563627103799712387857947320232741126706321050033) (549016880258937316163322783402714683014122558901252927411891177766094533977014643131559262573438186500839463033970206194184328923493798947325602734727495680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G032082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G032082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G032082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G032082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((916215161631 : Int) * 549755813888 - (458107580815 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G032082P04LogUp - q11EdgeS005G032082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (916215161630 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (458107580815 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (916215161630 : Int) = (1 : Int) * 1099511627776 * (458107580815 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P04LogUp - q11EdgeS005G032082P04LogDown) / q11EdgeS005G032082P04LogDown) = N3.frac (1) (916215161630) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (549016880258937316163322783402714683014122558901252927411891177766094533977014643131559262573438186500839463033970206194184328923493798947325602734727495680 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (8454859955987634668915170864401806118417487407079295082143124137597855823246025504226012643630948072112927730723141175390438665421804503788814282114803433472 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-25510069174595222600206066313748651728826573562948924290466751273406157970155925591777646537401852534972122137314733086843385502909576 : Int) * 549016880258937316163322783402714683014122558901252927411891177766094533977014643131559262573438186500839463033970206194184328923493798947325602734727495680 - (32182016524206041342835245443185743241359161004049517892300718491207549923918269129386923336228563627103799712387857947320232741126706321050033 : Int) * 139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365) * (8454859955987634668915170864401806118417487407079295082143124137597855823246025504226012643630948072112927730723141175390438665421804503788814282114803433472 : Int) = (-1541914127027240737053147900685916673018355081158963831858713213556912433773296504297635943449738289044156257787478034924376954774967014618396276786953875161 : Int) * 139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365 * 549016880258937316163322783402714683014122558901252927411891177766094533977014643131559262573438186500839463033970206194184328923493798947325602734727495680 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P04LogY) * q11EdgeS005G032082P04LogP6) / ((1 : Rat) - (q11EdgeS005G032082P04LogY ^ 2))))) = N3.frac (-1541914127027240737053147900685916673018355081158963831858713213556912433773296504297635943449738289044156257787478034924376954774967014618396276786953875161) (8454859955987634668915170864401806118417487407079295082143124137597855823246025504226012643630948072112927730723141175390438665421804503788814282114803433472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G032082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8454859955987634668915170864401806118417487407079295082143124137597855823246025504226012643630948072112927730723141175390438665421804503788814282114803433472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (8454859955987634668915170864401806118417487407079295082143124137597855823246025504226012643630948072112927730723141175390438665421804503788814282114803433472 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1541914127027240737053147900685916673018355081158963831858713213556912433773296504297635943449738289044156257787478034924376954774967014618396276786953875161 : Int) * 1 + (0 : Int) * 8454859955987634668915170864401806118417487407079295082143124137597855823246025504226012643630948072112927730723141175390438665421804503788814282114803433472) * (8454859955987634668915170864401806118417487407079295082143124137597855823246025504226012643630948072112927730723141175390438665421804503788814282114803433472 : Int) = (-1541914127027240737053147900685916673018355081158963831858713213556912433773296504297635943449738289044156257787478034924376954774967014618396276786953875161 : Int) * 8454859955987634668915170864401806118417487407079295082143124137597855823246025504226012643630948072112927730723141175390438665421804503788814282114803433472 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P04LogY) * q11EdgeS005G032082P04LogP6) / ((1 : Rat) - (q11EdgeS005G032082P04LogY ^ 2))))) + ((q11EdgeS005G032082P04LogK : Rat) * L2.lo)) = N3.frac (-1541914127027240737053147900685916673018355081158963831858713213556912433773296504297635943449738289044156257787478034924376954774967014618396276786953875161) (8454859955987634668915170864401806118417487407079295082143124137597855823246025504226012643630948072112927730723141175390438665421804503788814282114803433472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (549016880258937316163322783402714683014122558901252927411891177766094533977014643131559262573438186500839463033970206194184328923493798947325602734727495680 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-25510069174595222600206066313748651728826573562948924290466751273406157970155925591777646537401852534972122137314733086843385502909576 : Int) * 549016880258937316163322783402714683014122558901252927411891177766094533977014643131559262573438186500839463033970206194184328923493798947325602734727495680 + (32182016524206041342835245443185743241359161004049517892300718491207549923918269129386923336228563627103799712387857947320232741126706321050033 : Int) * 139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365) * (42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 : Int) = (-7709570635131247654721011773062786737293524801335649848498942442029147858218836558799896303802765859027002090138816189466177043750947757249847871161327670723 : Int) * 139880722640929893334575125667024601461290802444125921805238020397618093363352996010945829591353909773367710527937803080534825095707365 * 549016880258937316163322783402714683014122558901252927411891177766094533977014643131559262573438186500839463033970206194184328923493798947325602734727495680 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P04LogY) * q11EdgeS005G032082P04LogP6) / ((1 : Rat) - (q11EdgeS005G032082P04LogY ^ 2))))) = N3.frac (-7709570635131247654721011773062786737293524801335649848498942442029147858218836558799896303802765859027002090138816189466177043750947757249847871161327670723) (42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (916215161630 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-7709570635131247654721011773062786737293524801335649848498942442029147858218836558799896303802765859027002090138816189466177043750947757249847871161327670723 : Int) * 916215161630 + (1 : Int) * 42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360) * (42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 : Int) = (-7709570635085107510407388171688007712592471808139847392964111002557069733743683870623757365221981413884797616269630979469385663894078499421356873196937139651 : Int) * 42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 * 916215161630 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P04LogY) * q11EdgeS005G032082P04LogP6) / ((1 : Rat) - (q11EdgeS005G032082P04LogY ^ 2))))) + ((q11EdgeS005G032082P04LogUp - q11EdgeS005G032082P04LogDown) / q11EdgeS005G032082P04LogDown)) = N3.frac (-7709570635085107510407388171688007712592471808139847392964111002557069733743683870623757365221981413884797616269630979469385663894078499421356873196937139651) (42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G032082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7709570635085107510407388171688007712592471808139847392964111002557069733743683870623757365221981413884797616269630979469385663894078499421356873196937139651 : Int) * 1 + (0 : Int) * 42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360) * (42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 : Int) = (-7709570635085107510407388171688007712592471808139847392964111002557069733743683870623757365221981413884797616269630979469385663894078499421356873196937139651 : Int) * 42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P04LogY) * q11EdgeS005G032082P04LogP6) / ((1 : Rat) - (q11EdgeS005G032082P04LogY ^ 2))))) + ((q11EdgeS005G032082P04LogUp - q11EdgeS005G032082P04LogDown) / q11EdgeS005G032082P04LogDown)) + ((q11EdgeS005G032082P04LogK : Rat) * L2.hi)) = N3.frac (-7709570635085107510407388171688007712592471808139847392964111002557069733743683870623757365221981413884797616269630979469385663894078499421356873196937139651) (42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8454859955987634668915170864401806118417487407079295082143124137597855823246025504226012643630948072112927730723141175390438665421804503788814282114803433472 : Nat) := by decide +kernel
  have hInt114 : (-200518106808 : Int) * 8454859955987634668915170864401806118417487407079295082143124137597855823246025504226012643630948072112927730723141175390438665421804503788814282114803433472 ≤ (-1541914127027240737053147900685916673018355081158963831858713213556912433773296504297635943449738289044156257787478034924376954774967014618396276786953875161 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-1541914127027240737053147900685916673018355081158963831858713213556912433773296504297635943449738289044156257787478034924376954774967014618396276786953875161 : Int) * 1099511627776 < ((-200518106808 : Int)+1) * 8454859955987634668915170864401806118417487407079295082143124137597855823246025504226012643630948072112927730723141175390438665421804503788814282114803433472 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P04LogY) * q11EdgeS005G032082P04LogP6) / ((1 : Rat) - (q11EdgeS005G032082P04LogY ^ 2))))) + ((q11EdgeS005G032082P04LogK : Rat) * L2.lo))) = N3.frac (-200518106808) 1099511627776 := root129_rdn_cert (-200518106808 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 : Nat) := by decide +kernel
  have hInt118 : ((-200518106806 : Int)-1) * 42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 < (-7709570635085107510407388171688007712592471808139847392964111002557069733743683870623757365221981413884797616269630979469385663894078499421356873196937139651 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-7709570635085107510407388171688007712592471808139847392964111002557069733743683870623757365221981413884797616269630979469385663894078499421356873196937139651 : Int) * 1099511627776 ≤ (-200518106806 : Int) * 42274299779938173344575854322009030592087437035396475410715620687989279116230127521130063218154740360564638653615705876952193327109022518944071410574017167360 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P04LogY) * q11EdgeS005G032082P04LogP6) / ((1 : Rat) - (q11EdgeS005G032082P04LogY ^ 2))))) + ((q11EdgeS005G032082P04LogUp - q11EdgeS005G032082P04LogDown) / q11EdgeS005G032082P04LogDown)) + ((q11EdgeS005G032082P04LogK : Rat) * L2.hi))) = N3.frac (-200518106806) 1099511627776 := root129_rup_cert (-200518106806 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G032082P04LogPositive.lo = N3.frac (-25064763351) (137438953472) := by simp only [q11EdgeS005G032082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G032082P04LogPositive.hi = N3.frac (-100259053403) (549755813888) := by simp only [q11EdgeS005G032082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-200518106808 : Int) * 137438953472 = (-25064763351 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P04LogY) * q11EdgeS005G032082P04LogP6) / ((1 : Rat) - (q11EdgeS005G032082P04LogY ^ 2))))) + ((q11EdgeS005G032082P04LogK : Rat) * L2.lo))) = q11EdgeS005G032082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-200518106806 : Int) * 549755813888 = (-100259053403 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G032082P04LogY * q11EdgeS005G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P04LogY) * q11EdgeS005G032082P04LogP6) / ((1 : Rat) - (q11EdgeS005G032082P04LogY ^ 2))))) + ((q11EdgeS005G032082P04LogUp - q11EdgeS005G032082P04LogDown) / q11EdgeS005G032082P04LogDown)) + ((q11EdgeS005G032082P04LogK : Rat) * L2.hi))) = q11EdgeS005G032082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G032082P04LogValue : QI := ⟨((-25064763351 : Rat) / 137438953472), ((-100259053403 : Rat) / 549755813888)⟩
theorem q11EdgeS005G032082P04LogValue_exact : logI q11EdgeS005G032082P04LogArgument = q11EdgeS005G032082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082P04LogArgument q11EdgeS005G032082P04LogK q11EdgeS005G032082P04LogPositive q11EdgeS005G032082P04LogValue q11EdgeS005G032082P04LogK_exact q11EdgeS005G032082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P04LogArgument = N3.frac (29694408172878070548030443388725785587764761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35635021590241195227939553323391644025000000 < (29694408172878070548030443388725785587764761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P04LogPositive.lo = N3.frac (-25064763351) (137438953472) := by simp only [q11EdgeS005G032082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082P04LogPositive.hi = N3.frac (-100259053403) (549755813888) := by simp only [q11EdgeS005G032082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082P04LogValue.lo = N3.frac (-25064763351) (137438953472) := by simp only [q11EdgeS005G032082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082P04LogValue.hi = N3.frac (-100259053403) (549755813888) := by simp only [q11EdgeS005G032082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-25064763351 : Int) * 137438953472 = (-25064763351 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P04LogPositive.lo = q11EdgeS005G032082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-100259053403 : Int) * 549755813888 = (-100259053403 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082P04LogPositive.hi = q11EdgeS005G032082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082P04AtanMagnitude : Rat := ((4862430787045182520069 : Rat) / 2459913619230000000000)
def q11EdgeS005G032082P04AtanReduced : Rat := ((2459913619230000000000 : Rat) / 4862430787045182520069)
def q11EdgeS005G032082P04AtanRatio : Rat := ((57396451414817479931 : Rat) / 12184775193320365040138)
def q11EdgeS005G032082P04AtanDown : Rat := ((2589627823 : Rat) / 549755813888)
def q11EdgeS005G032082P04AtanUp : Rat := ((5179255647 : Rat) / 1099511627776)
def q11EdgeS005G032082P04AtanIndex : Nat := 2
theorem q11EdgeS005G032082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082P04AtanArgument = q11EdgeS005G032082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082P04AtanArgument = N3.frac (-4862430787045182520069) (2459913619230000000000) := by simp only [q11EdgeS005G032082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4862430787045182520069 : Int) * 1 < (0 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G032082P04AtanArgument) = N3.frac (4862430787045182520069) (2459913619230000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4862430787045182520069) (2459913619230000000000))
  have hBridge8 : q11EdgeS005G032082P04AtanMagnitude = N3.frac (4862430787045182520069) (2459913619230000000000) := by simp only [q11EdgeS005G032082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4862430787045182520069 : Int) * 2459913619230000000000 = (4862430787045182520069 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G032082P04AtanArgument) = q11EdgeS005G032082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G032082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082P04AtanMagnitude = q11EdgeS005G032082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G032082P04AtanMagnitude = N3.frac (4862430787045182520069) (2459913619230000000000) := by simp only [q11EdgeS005G032082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 2459913619230000000000 < (4862430787045182520069 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4862430787045182520069 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4862430787045182520069 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 2459913619230000000000 * (4862430787045182520069 : Int) = (2459913619230000000000 : Int) * 1 * (4862430787045182520069 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082P04AtanMagnitude) = N3.frac (2459913619230000000000) (4862430787045182520069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082P04AtanReduced = N3.frac (2459913619230000000000) (4862430787045182520069) := by simp only [q11EdgeS005G032082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4862430787045182520069 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4862430787045182520069 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2459913619230000000000 : Int) * 4862430787045182520069 = (2459913619230000000000 : Int) * 4862430787045182520069 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082P04AtanMagnitude) = q11EdgeS005G032082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082P04AtanIndex_exact : atIdx q11EdgeS005G032082P04AtanReduced = q11EdgeS005G032082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G032082P04AtanReduced = N3.frac (2459913619230000000000) (4862430787045182520069) := by simp only [q11EdgeS005G032082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4862430787045182520069 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4862430787045182520069 ≤ (2459913619230000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4862430787045182520069 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4862430787045182520069 ≤ (2459913619230000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4862430787045182520069 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (2459913619230000000000 : Int) * 8 < (5 : Int) * 4862430787045182520069 := by decide +kernel
  have hBridge37 : q11EdgeS005G032082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G032082P04AtanIndex]
theorem q11EdgeS005G032082P04AtanRatio_exact : (q11EdgeS005G032082P04AtanReduced - (q11EdgeS005G032082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082P04AtanReduced * ((q11EdgeS005G032082P04AtanIndex : Rat) / 4)) = q11EdgeS005G032082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G032082P04AtanReduced = N3.frac (2459913619230000000000) (4862430787045182520069) := by simp only [q11EdgeS005G032082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G032082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G032082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G032082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4862430787045182520069 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9724861574090365040138 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2459913619230000000000 : Int) * 2 - (1 : Int) * 4862430787045182520069) * (9724861574090365040138 : Int) = (57396451414817479931 : Int) * 4862430787045182520069 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P04AtanReduced - ((q11EdgeS005G032082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (57396451414817479931) (9724861574090365040138) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4862430787045182520069 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4862430787045182520069 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2459913619230000000000 : Int) * (1 : Int) * (4862430787045182520069 : Int) = (1229956809615000000000 : Int) * 4862430787045182520069 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P04AtanReduced * ((q11EdgeS005G032082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1229956809615000000000) (4862430787045182520069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4862430787045182520069 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4862430787045182520069 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4862430787045182520069 + (1229956809615000000000 : Int) * 1) * (4862430787045182520069 : Int) = (6092387596660182520069 : Int) * 1 * 4862430787045182520069 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082P04AtanReduced * ((q11EdgeS005G032082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6092387596660182520069) (4862430787045182520069) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9724861574090365040138 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4862430787045182520069 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12184775193320365040138 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6092387596660182520069 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (57396451414817479931 : Int) * 4862430787045182520069 * (12184775193320365040138 : Int) = (57396451414817479931 : Int) * 9724861574090365040138 * (6092387596660182520069 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082P04AtanReduced - ((q11EdgeS005G032082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P04AtanReduced * ((q11EdgeS005G032082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57396451414817479931) (12184775193320365040138) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082P04AtanRatio = N3.frac (57396451414817479931) (12184775193320365040138) := by simp only [q11EdgeS005G032082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (12184775193320365040138 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (12184775193320365040138 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (57396451414817479931 : Int) * 12184775193320365040138 = (57396451414817479931 : Int) * 12184775193320365040138 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082P04AtanReduced - ((q11EdgeS005G032082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P04AtanReduced * ((q11EdgeS005G032082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082P04AtanDown_exact : rdn q11EdgeS005G032082P04AtanRatio = q11EdgeS005G032082P04AtanDown := by
  have hBridge1 : q11EdgeS005G032082P04AtanRatio = N3.frac (57396451414817479931) (12184775193320365040138) := by simp only [q11EdgeS005G032082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12184775193320365040138 : Nat) := by decide +kernel
  have hInt3 : (5179255646 : Int) * 12184775193320365040138 ≤ (57396451414817479931 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (57396451414817479931 : Int) * 1099511627776 < ((5179255646 : Int)+1) * 12184775193320365040138 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082P04AtanRatio) = N3.frac (5179255646) 1099511627776 := root129_rdn_cert (5179255646 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5179255646 : Int) * 549755813888 = (2589627823 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082P04AtanRatio) = q11EdgeS005G032082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082P04AtanUp_exact : rup q11EdgeS005G032082P04AtanRatio = q11EdgeS005G032082P04AtanUp := by
  have hBridge1 : q11EdgeS005G032082P04AtanRatio = N3.frac (57396451414817479931) (12184775193320365040138) := by simp only [q11EdgeS005G032082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12184775193320365040138 : Nat) := by decide +kernel
  have hInt3 : ((5179255647 : Int)-1) * 12184775193320365040138 < (57396451414817479931 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (57396451414817479931 : Int) * 1099511627776 ≤ (5179255647 : Int) * 12184775193320365040138 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082P04AtanRatio) = N3.frac (5179255647) 1099511627776 := root129_rup_cert (5179255647 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P04AtanUp = N3.frac (5179255647) (1099511627776) := by simp only [q11EdgeS005G032082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5179255647 : Int) * 1099511627776 = (5179255647 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082P04AtanRatio) = q11EdgeS005G032082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082P04AtanH0 : Rat := ((8737724267773420932232957704800290757701532356763729726228653879543458486913271980061811006925232096913458126526156198757 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G032082P04AtanH1 : Rat := ((9636844461675365970462754620114051029687830925682240238178691580224798839888042454241751010334907 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G032082P04AtanH2 : Rat := ((19131337657569985737356239571503315979923221687224863610804208272270995237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G032082P04AtanH3 : Rat := ((9042885318970885273410098860819943182135954493695 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G032082P04AtanH4 : Rat := ((3324485648389875328968023 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G032082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P04AtanP1 : Rat := ((6706172261655719329 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G032082P04AtanP2 : Rat := ((44972746403000585671712633576424210241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G032082P04AtanP3 : Rat := ((301594984458279553893056023276735684656582078259583448289 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G032082P04AtanP4 : Rat := ((2022547919028602116939815361390589208415243548747519274120219257960569278081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G032082P04AtanP5 : Rat := ((13563554752459109346563449294947014998075183718826499701824171695813850361598379906622287727649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G032082P04AtanP6 : Rat := ((90959534650389885657826887618919892872450945212763891531758668377667019054915725020343853203377895709607937027521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G032082P04AtanH6_exact : hsum (-q11EdgeS005G032082P04AtanDown ^ 2) 6 0 = q11EdgeS005G032082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge8 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (-6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082P04AtanH5_exact : hsum (-q11EdgeS005G032082P04AtanDown ^ 2) 5 1 = q11EdgeS005G032082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge8 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (-6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6706172261655719329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH6)) = q11EdgeS005G032082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P04AtanDown ^ 2) 5 0 q11EdgeS005G032082P04AtanH6 q11EdgeS005G032082P04AtanH5 q11EdgeS005G032082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6f7a79da5d003db5 : q11EdgeS005G032082P04AtanH4 = N3.frac (3324485648389875328968023) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanH4_exact : hsum (-q11EdgeS005G032082P04AtanDown ^ 2) 4 2 = q11EdgeS005G032082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge8 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (-6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P04AtanH4 = N3.frac (3324485648389875328968023) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6f7a79da5d003db5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6706172261655719329 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-6706172261655719329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH5) = N3.frac (-6706172261655719329) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-6706172261655719329 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324485648389875328968023 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH5)) = N3.frac (3324485648389875328968023) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324485648389875328968023 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324485648389875328968023 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH5)) = q11EdgeS005G032082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P04AtanDown ^ 2) 4 1 q11EdgeS005G032082P04AtanH5 q11EdgeS005G032082P04AtanH4 q11EdgeS005G032082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7ffd9225150578c2 : q11EdgeS005G032082P04AtanH3 = N3.frac (9042885318970885273410098860819943182135954493695) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanH3_exact : hsum (-q11EdgeS005G032082P04AtanDown ^ 2) 3 3 = q11EdgeS005G032082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge8 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (-6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P04AtanH3 = N3.frac (9042885318970885273410098860819943182135954493695) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7ffd9225150578c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P04AtanH4 = N3.frac (3324485648389875328968023) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6f7a79da5d003db5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6706172261655719329 : Int) * (3324485648389875328968023 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-22294573439504710743005944579714569304016567 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH4) = N3.frac (-22294573439504710743005944579714569304016567) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-22294573439504710743005944579714569304016567 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042885318970885273410098860819943182135954493695 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH4)) = N3.frac (9042885318970885273410098860819943182135954493695) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042885318970885273410098860819943182135954493695 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042885318970885273410098860819943182135954493695 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH4)) = q11EdgeS005G032082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P04AtanDown ^ 2) 3 2 q11EdgeS005G032082P04AtanH4 q11EdgeS005G032082P04AtanH3 q11EdgeS005G032082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d8ad1c1f073b27b4 : q11EdgeS005G032082P04AtanH2 = N3.frac (19131337657569985737356239571503315979923221687224863610804208272270995237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanH2_exact : hsum (-q11EdgeS005G032082P04AtanDown ^ 2) 2 4 = q11EdgeS005G032082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge8 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (-6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P04AtanH2 = N3.frac (19131337657569985737356239571503315979923221687224863610804208272270995237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d8ad1c1f073b27b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P04AtanH3 = N3.frac (9042885318970885273410098860819943182135954493695) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7ffd9225150578c2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6706172261655719329 : Int) * (9042885318970885273410098860819943182135954493695 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-60643146691416282580735745719714854250476726289584021261775220130655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH3) = N3.frac (-60643146691416282580735745719714854250476726289584021261775220130655) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-60643146691416282580735745719714854250476726289584021261775220130655 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131337657569985737356239571503315979923221687224863610804208272270995237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH3)) = N3.frac (19131337657569985737356239571503315979923221687224863610804208272270995237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131337657569985737356239571503315979923221687224863610804208272270995237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131337657569985737356239571503315979923221687224863610804208272270995237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH3)) = q11EdgeS005G032082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P04AtanDown ^ 2) 2 3 q11EdgeS005G032082P04AtanH3 q11EdgeS005G032082P04AtanH2 q11EdgeS005G032082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_966fa0a3d3a1b702 : q11EdgeS005G032082P04AtanH1 = N3.frac (9636844461675365970462754620114051029687830925682240238178691580224798839888042454241751010334907) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanH1_exact : hsum (-q11EdgeS005G032082P04AtanDown ^ 2) 1 5 = q11EdgeS005G032082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge8 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (-6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P04AtanH1 = N3.frac (9636844461675365970462754620114051029687830925682240238178691580224798839888042454241751010334907) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_966fa0a3d3a1b702
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P04AtanH2 = N3.frac (19131337657569985737356239571503315979923221687224863610804208272270995237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d8ad1c1f073b27b4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6706172261655719329 : Int) * (19131337657569985737356239571503315979923221687224863610804208272270995237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-128298045927565342909718268107924867339868544064251230812548816856563536331902307159967835973 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH2) = N3.frac (-128298045927565342909718268107924867339868544064251230812548816856563536331902307159967835973) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-128298045927565342909718268107924867339868544064251230812548816856563536331902307159967835973 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636844461675365970462754620114051029687830925682240238178691580224798839888042454241751010334907 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH2)) = N3.frac (9636844461675365970462754620114051029687830925682240238178691580224798839888042454241751010334907) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636844461675365970462754620114051029687830925682240238178691580224798839888042454241751010334907 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636844461675365970462754620114051029687830925682240238178691580224798839888042454241751010334907 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH2)) = q11EdgeS005G032082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P04AtanDown ^ 2) 1 4 q11EdgeS005G032082P04AtanH2 q11EdgeS005G032082P04AtanH1 q11EdgeS005G032082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bab3ad78d898ac89 : q11EdgeS005G032082P04AtanH0 = N3.frac (8737724267773420932232957704800290757701532356763729726228653879543458486913271980061811006925232096913458126526156198757) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanH0_exact : hsum (-q11EdgeS005G032082P04AtanDown ^ 2) 0 6 = q11EdgeS005G032082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge8 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (-6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P04AtanH0 = N3.frac (8737724267773420932232957704800290757701532356763729726228653879543458486913271980061811006925232096913458126526156198757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bab3ad78d898ac89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P04AtanH1 = N3.frac (9636844461675365970462754620114051029687830925682240238178691580224798839888042454241751010334907) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_966fa0a3d3a1b702
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6706172261655719329 : Int) * (9636844461675365970462754620114051029687830925682240238178691580224798839888042454241751010334907 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-64626339018777882042227807557039712950623854687726855559665782072773133949445125416677758046795591819696604283317403 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH1) = N3.frac (-64626339018777882042227807557039712950623854687726855559665782072773133949445125416677758046795591819696604283317403) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-64626339018777882042227807557039712950623854687726855559665782072773133949445125416677758046795591819696604283317403 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737724267773420932232957704800290757701532356763729726228653879543458486913271980061811006925232096913458126526156198757 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH1)) = N3.frac (8737724267773420932232957704800290757701532356763729726228653879543458486913271980061811006925232096913458126526156198757) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737724267773420932232957704800290757701532356763729726228653879543458486913271980061811006925232096913458126526156198757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737724267773420932232957704800290757701532356763729726228653879543458486913271980061811006925232096913458126526156198757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P04AtanDown ^ 2)) * q11EdgeS005G032082P04AtanH1)) = q11EdgeS005G032082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P04AtanDown ^ 2) 0 5 q11EdgeS005G032082P04AtanH1 q11EdgeS005G032082P04AtanH0 q11EdgeS005G032082P04AtanH1_exact hBridge33
theorem q11EdgeS005G032082P04AtanP0_exact : (q11EdgeS005G032082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G032082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f94718615e7fb1fb : q11EdgeS005G032082P04AtanP1 = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanP1_exact : (q11EdgeS005G032082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G032082P04AtanP1 = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f94718615e7fb1fb
  have hBridge2 : q11EdgeS005G032082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge10 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6706172261655719329 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P04AtanP0 * (q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6706172261655719329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (6706172261655719329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P04AtanP0 * (q11EdgeS005G032082P04AtanDown ^ 2)) = q11EdgeS005G032082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P04AtanDown ^ 2) 0 q11EdgeS005G032082P04AtanP0 q11EdgeS005G032082P04AtanP1 q11EdgeS005G032082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_680a579c3414b4b3 : q11EdgeS005G032082P04AtanP2 = N3.frac (44972746403000585671712633576424210241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanP2_exact : (q11EdgeS005G032082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G032082P04AtanP2 = N3.frac (44972746403000585671712633576424210241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_680a579c3414b4b3
  have hBridge2 : q11EdgeS005G032082P04AtanP1 = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f94718615e7fb1fb
  have hBridge3 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge10 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6706172261655719329 : Int) * (6706172261655719329 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (44972746403000585671712633576424210241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P04AtanP1 * (q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (44972746403000585671712633576424210241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44972746403000585671712633576424210241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (44972746403000585671712633576424210241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P04AtanP1 * (q11EdgeS005G032082P04AtanDown ^ 2)) = q11EdgeS005G032082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P04AtanDown ^ 2) 1 q11EdgeS005G032082P04AtanP1 q11EdgeS005G032082P04AtanP2 q11EdgeS005G032082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e5a1f132b317d578 : q11EdgeS005G032082P04AtanP3 = N3.frac (301594984458279553893056023276735684656582078259583448289) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanP3_exact : (q11EdgeS005G032082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G032082P04AtanP3 = N3.frac (301594984458279553893056023276735684656582078259583448289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e5a1f132b317d578
  have hBridge2 : q11EdgeS005G032082P04AtanP2 = N3.frac (44972746403000585671712633576424210241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_680a579c3414b4b3
  have hBridge3 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge10 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44972746403000585671712633576424210241 : Int) * (6706172261655719329 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (301594984458279553893056023276735684656582078259583448289 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P04AtanP2 * (q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (301594984458279553893056023276735684656582078259583448289) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301594984458279553893056023276735684656582078259583448289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (301594984458279553893056023276735684656582078259583448289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P04AtanP2 * (q11EdgeS005G032082P04AtanDown ^ 2)) = q11EdgeS005G032082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P04AtanDown ^ 2) 2 q11EdgeS005G032082P04AtanP2 q11EdgeS005G032082P04AtanP3 q11EdgeS005G032082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dc1f63a87154b3d4 : q11EdgeS005G032082P04AtanP4 = N3.frac (2022547919028602116939815361390589208415243548747519274120219257960569278081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanP4_exact : (q11EdgeS005G032082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G032082P04AtanP4 = N3.frac (2022547919028602116939815361390589208415243548747519274120219257960569278081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc1f63a87154b3d4
  have hBridge2 : q11EdgeS005G032082P04AtanP3 = N3.frac (301594984458279553893056023276735684656582078259583448289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e5a1f132b317d578
  have hBridge3 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge10 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301594984458279553893056023276735684656582078259583448289 : Int) * (6706172261655719329 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2022547919028602116939815361390589208415243548747519274120219257960569278081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P04AtanP3 * (q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (2022547919028602116939815361390589208415243548747519274120219257960569278081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2022547919028602116939815361390589208415243548747519274120219257960569278081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2022547919028602116939815361390589208415243548747519274120219257960569278081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P04AtanP3 * (q11EdgeS005G032082P04AtanDown ^ 2)) = q11EdgeS005G032082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P04AtanDown ^ 2) 3 q11EdgeS005G032082P04AtanP3 q11EdgeS005G032082P04AtanP4 q11EdgeS005G032082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_32d2db42b09f6518 : q11EdgeS005G032082P04AtanP5 = N3.frac (13563554752459109346563449294947014998075183718826499701824171695813850361598379906622287727649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanP5_exact : (q11EdgeS005G032082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G032082P04AtanP5 = N3.frac (13563554752459109346563449294947014998075183718826499701824171695813850361598379906622287727649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_32d2db42b09f6518
  have hBridge2 : q11EdgeS005G032082P04AtanP4 = N3.frac (2022547919028602116939815361390589208415243548747519274120219257960569278081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc1f63a87154b3d4
  have hBridge3 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge10 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2022547919028602116939815361390589208415243548747519274120219257960569278081 : Int) * (6706172261655719329 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13563554752459109346563449294947014998075183718826499701824171695813850361598379906622287727649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P04AtanP4 * (q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (13563554752459109346563449294947014998075183718826499701824171695813850361598379906622287727649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13563554752459109346563449294947014998075183718826499701824171695813850361598379906622287727649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13563554752459109346563449294947014998075183718826499701824171695813850361598379906622287727649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P04AtanP4 * (q11EdgeS005G032082P04AtanDown ^ 2)) = q11EdgeS005G032082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P04AtanDown ^ 2) 4 q11EdgeS005G032082P04AtanP4 q11EdgeS005G032082P04AtanP5 q11EdgeS005G032082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0e3eca7d420b9080 : q11EdgeS005G032082P04AtanP6 = N3.frac (90959534650389885657826887618919892872450945212763891531758668377667019054915725020343853203377895709607937027521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanP6_exact : (q11EdgeS005G032082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G032082P04AtanP6 = N3.frac (90959534650389885657826887618919892872450945212763891531758668377667019054915725020343853203377895709607937027521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0e3eca7d420b9080
  have hBridge2 : q11EdgeS005G032082P04AtanP5 = N3.frac (13563554752459109346563449294947014998075183718826499701824171695813850361598379906622287727649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_32d2db42b09f6518
  have hBridge3 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2589627823 : Int) * (2589627823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6706172261655719329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P04AtanDown ^ 2) = (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanDown) := pow_two q11EdgeS005G032082P04AtanDown
  have hBridge10 : (q11EdgeS005G032082P04AtanDown ^ 2) = N3.frac (6706172261655719329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13563554752459109346563449294947014998075183718826499701824171695813850361598379906622287727649 : Int) * (6706172261655719329 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (90959534650389885657826887618919892872450945212763891531758668377667019054915725020343853203377895709607937027521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P04AtanP5 * (q11EdgeS005G032082P04AtanDown ^ 2)) = N3.frac (90959534650389885657826887618919892872450945212763891531758668377667019054915725020343853203377895709607937027521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90959534650389885657826887618919892872450945212763891531758668377667019054915725020343853203377895709607937027521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (90959534650389885657826887618919892872450945212763891531758668377667019054915725020343853203377895709607937027521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P04AtanP5 * (q11EdgeS005G032082P04AtanDown ^ 2)) = q11EdgeS005G032082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P04AtanDown ^ 2) 5 q11EdgeS005G032082P04AtanP5 q11EdgeS005G032082P04AtanP6 q11EdgeS005G032082P04AtanP5_exact hBridge19
def q11EdgeS005G032082P04AtanSeries : QI := ⟨((88903467964504309994742566219392137227819659734441342910321659444879389741058336692756836016366529389136379996124261034904573493715359462114739121303644697 : Rat) / (45045 * 2 ^ 507)), ((88903467981669735220448605047023537226961215392806522833495631204111076558153413702849543164916540609108403863288436029549793831587118523555754463495132647 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G032082P04AtanShifted : QI := ⟨((843009553487750338235647479320129494349271116397680259499261463711740429408689643268879708205848182948489774472621594282421905075559633969957006546578462365563846669350089 : Rat) / (4295825958251953125 * 2 ^ 507)), ((168601910697877472150848437046334375488575018038995468823586167975094685995753627259286780560742623718557203766035648128712231294838853212609853759711152451480596930367243 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G032082P04AtanPositive : QI := ⟨((396861296784068253678569742344910704026303712769889456906096017734686006245083815431353013084274157323597992181177562184037505410721012397915140673360501458272452867780853 : Rat) / (859165191650390625 * 2 ^ 507)), ((1984306483921978290920443044096830870909127916668570492428665983450689023826886416600084051697644448173218633321844137015144020315430974807680794678906113795145200143977271 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G032082P04AtanValue : QI := ⟨((-1212143671553 : Rat) / 1099511627776), ((-1212143671551 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_95532246c82a8b3c : q11EdgeS005G032082P04AtanSeries.lo = N3.frac (88903467964504309994742566219392137227819659734441342910321659444879389741058336692756836016366529389136379996124261034904573493715359462114739121303644697) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4fa593ffec03890 : q11EdgeS005G032082P04AtanSeries.hi = N3.frac (88903467981669735220448605047023537226961215392806522833495631204111076558153413702849543164916540609108403863288436029549793831587118523555754463495132647) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanSeries_exact : atser q11EdgeS005G032082P04AtanRatio = q11EdgeS005G032082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082P04AtanRatio q11EdgeS005G032082P04AtanDown q11EdgeS005G032082P04AtanUp q11EdgeS005G032082P04AtanH0 q11EdgeS005G032082P04AtanP6 q11EdgeS005G032082P04AtanSeries
    q11EdgeS005G032082P04AtanDown_exact q11EdgeS005G032082P04AtanUp_exact q11EdgeS005G032082P04AtanH0_exact q11EdgeS005G032082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P04AtanDown = N3.frac (2589627823) (549755813888) := by simp only [q11EdgeS005G032082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P04AtanUp = N3.frac (5179255647) (1099511627776) := by simp only [q11EdgeS005G032082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P04AtanH0 = N3.frac (8737724267773420932232957704800290757701532356763729726228653879543458486913271980061811006925232096913458126526156198757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bab3ad78d898ac89
  have hBridge7 : q11EdgeS005G032082P04AtanP6 = N3.frac (90959534650389885657826887618919892872450945212763891531758668377667019054915725020343853203377895709607937027521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0e3eca7d420b9080
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (2589627823 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G032082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2589627823 : Int) * (8737724267773420932232957704800290757701532356763729726228653879543458486913271980061811006925232096913458126526156198757 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (22627453873528353106001064789933053604633639720810116736293894946302630635356090507534367043301226718899723587597588429545045216011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanH0) = N3.frac (22627453873528353106001064789933053604633639720810116736293894946302630635356090507534367043301226718899723587597588429545045216011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2589627823 : Int) * (90959534650389885657826887618919892872450945212763891531758668377667019054915725020343853203377895709607937027521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (235551341697782225697297165895449175790678357925622028240396335752236784374080926432899683282495076312793042148100298316783 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanP6) = N3.frac (235551341697782225697297165895449175790678357925622028240396335752236784374080926432899683282495076312793042148100298316783) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (235551341697782225697297165895449175790678357925622028240396335752236784374080926432899683282495076312793042148100298316783 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (235551341697782225697297165895449175790678357925622028240396335752236784374080926432899683282495076312793042148100298316783 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanP6) / (13 : Rat)) = N3.frac (235551341697782225697297165895449175790678357925622028240396335752236784374080926432899683282495076312793042148100298316783) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((22627453873528353106001064789933053604633639720810116736293894946302630635356090507534367043301226718899723587597588429545045216011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (235551341697782225697297165895449175790678357925622028240396335752236784374080926432899683282495076312793042148100298316783 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (88903467964504309994742566219392137227819659734441342910321659444879389741058336692756836016366529389136379996124261034904573493715359462114739121303644697 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanH0) - ((q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanP6) / (13 : Rat))) = N3.frac (88903467964504309994742566219392137227819659734441342910321659444879389741058336692756836016366529389136379996124261034904573493715359462114739121303644697) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((22627453873528353106001064789933053604633639720810116736293894946302630635356090507534367043301226718899723587597588429545045216011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (235551341697782225697297165895449175790678357925622028240396335752236784374080926432899683282495076312793042148100298316783 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (88903467964504309994742566221024508025785290558523612269977122233108790761482897348462782623129530304848760816304255840052264372563015244201074188638950887 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanH0) + ((q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanP6) / (13 : Rat))) = N3.frac (88903467964504309994742566221024508025785290558523612269977122233108790761482897348462782623129530304848760816304255840052264372563015244201074188638950887) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((5179255647 : Int) * 549755813888 - (2589627823 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082P04AtanUp - q11EdgeS005G032082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((88903467964504309994742566221024508025785290558523612269977122233108790761482897348462782623129530304848760816304255840052264372563015244201074188638950887 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (88903467981669735220448605047023537226961215392806522833495631204111076558153413702849543164916540609108403863288436029549793831587118523555754463495132647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanH0) + ((q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P04AtanUp - q11EdgeS005G032082P04AtanDown)) = N3.frac (88903467981669735220448605047023537226961215392806522833495631204111076558153413702849543164916540609108403863288436029549793831587118523555754463495132647) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G032082P04AtanSeries.lo = N3.frac (88903467964504309994742566219392137227819659734441342910321659444879389741058336692756836016366529389136379996124261034904573493715359462114739121303644697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95532246c82a8b3c
  have hBridge52 : q11EdgeS005G032082P04AtanSeries.hi = N3.frac (88903467981669735220448605047023537226961215392806522833495631204111076558153413702849543164916540609108403863288436029549793831587118523555754463495132647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4fa593ffec03890
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (88903467964504309994742566219392137227819659734441342910321659444879389741058336692756836016366529389136379996124261034904573493715359462114739121303644697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (88903467964504309994742566219392137227819659734441342910321659444879389741058336692756836016366529389136379996124261034904573493715359462114739121303644697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanH0) - ((q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanP6) / (13 : Rat))) = q11EdgeS005G032082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (88903467981669735220448605047023537226961215392806522833495631204111076558153413702849543164916540609108403863288436029549793831587118523555754463495132647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (88903467981669735220448605047023537226961215392806522833495631204111076558153413702849543164916540609108403863288436029549793831587118523555754463495132647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanH0) + ((q11EdgeS005G032082P04AtanDown * q11EdgeS005G032082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P04AtanUp - q11EdgeS005G032082P04AtanDown)) = q11EdgeS005G032082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_565daa59c69c7d1e : q11EdgeS005G032082P04AtanShifted.lo = N3.frac (843009553487750338235647479320129494349271116397680259499261463711740429408689643268879708205848182948489774472621594282421905075559633969957006546578462365563846669350089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_794765a960dfc603 : q11EdgeS005G032082P04AtanShifted.hi = N3.frac (168601910697877472150848437046334375488575018038995468823586167975094685995753627259286780560742623718557203766035648128712231294838853212609853759711152451480596930367243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanShifted_exact : atanS q11EdgeS005G032082P04AtanReduced = q11EdgeS005G032082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082P04AtanReduced q11EdgeS005G032082P04AtanRatio q11EdgeS005G032082P04AtanIndex q11EdgeS005G032082P04AtanSeries q11EdgeS005G032082P04AtanShifted
    q11EdgeS005G032082P04AtanIndex_exact q11EdgeS005G032082P04AtanRatio_exact q11EdgeS005G032082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P04AtanSeries.lo = N3.frac (88903467964504309994742566219392137227819659734441342910321659444879389741058336692756836016366529389136379996124261034904573493715359462114739121303644697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95532246c82a8b3c
  have hBridge9 : q11EdgeS005G032082P04AtanSeries.hi = N3.frac (88903467981669735220448605047023537226961215392806522833495631204111076558153413702849543164916540609108403863288436029549793831587118523555754463495132647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4fa593ffec03890
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (88903467964504309994742566219392137227819659734441342910321659444879389741058336692756836016366529389136379996124261034904573493715359462114739121303644697 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (843009553487750338235647479320129494349271116397680259499261463711740429408689643268879708205848182948489774472621594282421905075559633969957006546578462365563846669350089 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G032082P04AtanSeries.lo) = N3.frac (843009553487750338235647479320129494349271116397680259499261463711740429408689643268879708205848182948489774472621594282421905075559633969957006546578462365563846669350089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (88903467981669735220448605047023537226961215392806522833495631204111076558153413702849543164916540609108403863288436029549793831587118523555754463495132647 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (168601910697877472150848437046334375488575018038995468823586167975094685995753627259286780560742623718557203766035648128712231294838853212609853759711152451480596930367243 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G032082P04AtanSeries.hi) = N3.frac (168601910697877472150848437046334375488575018038995468823586167975094685995753627259286780560742623718557203766035648128712231294838853212609853759711152451480596930367243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082P04AtanShifted.lo = N3.frac (843009553487750338235647479320129494349271116397680259499261463711740429408689643268879708205848182948489774472621594282421905075559633969957006546578462365563846669350089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_565daa59c69c7d1e
  have hBridge21 : q11EdgeS005G032082P04AtanShifted.hi = N3.frac (168601910697877472150848437046334375488575018038995468823586167975094685995753627259286780560742623718557203766035648128712231294838853212609853759711152451480596930367243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_794765a960dfc603
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (843009553487750338235647479320129494349271116397680259499261463711740429408689643268879708205848182948489774472621594282421905075559633969957006546578462365563846669350089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (843009553487750338235647479320129494349271116397680259499261463711740429408689643268879708205848182948489774472621594282421905075559633969957006546578462365563846669350089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G032082P04AtanSeries.lo) = q11EdgeS005G032082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (168601910697877472150848437046334375488575018038995468823586167975094685995753627259286780560742623718557203766035648128712231294838853212609853759711152451480596930367243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (168601910697877472150848437046334375488575018038995468823586167975094685995753627259286780560742623718557203766035648128712231294838853212609853759711152451480596930367243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G032082P04AtanSeries.hi) = q11EdgeS005G032082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a3cac964b3896e16 : q11EdgeS005G032082P04AtanPositive.lo = N3.frac (396861296784068253678569742344910704026303712769889456906096017734686006245083815431353013084274157323597992181177562184037505410721012397915140673360501458272452867780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9e8f2d60763fea0 : q11EdgeS005G032082P04AtanPositive.hi = N3.frac (1984306483921978290920443044096830870909127916668570492428665983450689023826886416600084051697644448173218633321844137015144020315430974807680794678906113795145200143977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P04AtanPositive_exact : atanP q11EdgeS005G032082P04AtanMagnitude = q11EdgeS005G032082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082P04AtanMagnitude q11EdgeS005G032082P04AtanReduced q11EdgeS005G032082P04AtanShifted q11EdgeS005G032082P04AtanPositive
    q11EdgeS005G032082P04AtanReduced_exact q11EdgeS005G032082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P04AtanMagnitude = N3.frac (4862430787045182520069) (2459913619230000000000) := by simp only [q11EdgeS005G032082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 2459913619230000000000 < (4862430787045182520069 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (2 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS005G032082P04AtanShifted.lo = N3.frac (843009553487750338235647479320129494349271116397680259499261463711740429408689643268879708205848182948489774472621594282421905075559633969957006546578462365563846669350089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_565daa59c69c7d1e
  have hBridge24 : q11EdgeS005G032082P04AtanShifted.hi = N3.frac (168601910697877472150848437046334375488575018038995468823586167975094685995753627259286780560742623718557203766035648128712231294838853212609853759711152451480596930367243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_794765a960dfc603
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (168601910697877472150848437046334375488575018038995468823586167975094685995753627259286780560742623718557203766035648128712231294838853212609853759711152451480596930367243 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (396861296784068253678569742344910704026303712769889456906096017734686006245083815431353013084274157323597992181177562184037505410721012397915140673360501458272452867780853 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P04AtanShifted.hi) = N3.frac (396861296784068253678569742344910704026303712769889456906096017734686006245083815431353013084274157323597992181177562184037505410721012397915140673360501458272452867780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (843009553487750338235647479320129494349271116397680259499261463711740429408689643268879708205848182948489774472621594282421905075559633969957006546578462365563846669350089 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1984306483921978290920443044096830870909127916668570492428665983450689023826886416600084051697644448173218633321844137015144020315430974807680794678906113795145200143977271 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P04AtanShifted.lo) = N3.frac (1984306483921978290920443044096830870909127916668570492428665983450689023826886416600084051697644448173218633321844137015144020315430974807680794678906113795145200143977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082P04AtanPositive.lo = N3.frac (396861296784068253678569742344910704026303712769889456906096017734686006245083815431353013084274157323597992181177562184037505410721012397915140673360501458272452867780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3cac964b3896e16
  have hBridge46 : q11EdgeS005G032082P04AtanPositive.hi = N3.frac (1984306483921978290920443044096830870909127916668570492428665983450689023826886416600084051697644448173218633321844137015144020315430974807680794678906113795145200143977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9e8f2d60763fea0
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (396861296784068253678569742344910704026303712769889456906096017734686006245083815431353013084274157323597992181177562184037505410721012397915140673360501458272452867780853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (396861296784068253678569742344910704026303712769889456906096017734686006245083815431353013084274157323597992181177562184037505410721012397915140673360501458272452867780853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P04AtanShifted.hi) = q11EdgeS005G032082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1984306483921978290920443044096830870909127916668570492428665983450689023826886416600084051697644448173218633321844137015144020315430974807680794678906113795145200143977271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1984306483921978290920443044096830870909127916668570492428665983450689023826886416600084051697644448173218633321844137015144020315430974807680794678906113795145200143977271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P04AtanShifted.lo) = q11EdgeS005G032082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082P04AtanValue_exact : atanI q11EdgeS005G032082P04AtanArgument = q11EdgeS005G032082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082P04AtanArgument q11EdgeS005G032082P04AtanMagnitude q11EdgeS005G032082P04AtanPositive q11EdgeS005G032082P04AtanValue
    q11EdgeS005G032082P04AtanMagnitude_exact q11EdgeS005G032082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P04AtanArgument = N3.frac (-4862430787045182520069) (2459913619230000000000) := by simp only [q11EdgeS005G032082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4862430787045182520069 : Int) * 1 < (0 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P04AtanPositive.lo = N3.frac (396861296784068253678569742344910704026303712769889456906096017734686006245083815431353013084274157323597992181177562184037505410721012397915140673360501458272452867780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3cac964b3896e16
  have hBridge10 : q11EdgeS005G032082P04AtanPositive.hi = N3.frac (1984306483921978290920443044096830870909127916668570492428665983450689023826886416600084051697644448173218633321844137015144020315430974807680794678906113795145200143977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9e8f2d60763fea0
  have hBridge11 : (-q11EdgeS005G032082P04AtanPositive.hi) = N3.frac (-1984306483921978290920443044096830870909127916668570492428665983450689023826886416600084051697644448173218633321844137015144020315430974807680794678906113795145200143977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1984306483921978290920443044096830870909127916668570492428665983450689023826886416600084051697644448173218633321844137015144020315430974807680794678906113795145200143977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1212143671553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1984306483921978290920443044096830870909127916668570492428665983450689023826886416600084051697644448173218633321844137015144020315430974807680794678906113795145200143977271 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 637380636546235373533100324048669549508580395615004215604819090230519704273478379030195417886568456063787522991100253722774022831459846620226675426539983422241200043720704 rfl
  have hInt14 : (-1984306483921978290920443044096830870909127916668570492428665983450689023826886416600084051697644448173218633321844137015144020315430974807680794678906113795145200143977271 : Int) * 1099511627776 < ((-1212143671553 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1162544655600758163267975480316555106394723327090194190672950192922438631408266803156290193793367490699660849647155891279791789193801475768532889090836016577758799956279295 rfl
  have hBridge15 : (rdn (-q11EdgeS005G032082P04AtanPositive.hi)) = N3.frac (-1212143671553) 1099511627776 := root129_rdn_cert (-1212143671553 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G032082P04AtanPositive.lo) = N3.frac (-396861296784068253678569742344910704026303712769889456906096017734686006245083815431353013084274157323597992181177562184037505410721012397915140673360501458272452867780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (396861296784068253678569742344910704026303712769889456906096017734686006245083815431353013084274157323597992181177562184037505410721012397915140673360501458272452867780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1212143671551 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (-396861296784068253678569742344910704026303712769889456906096017734686006245083815431353013084274157323597992181177562184037505410721012397915140673360501458272452867780853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 127476129684093620153333217861928757120265898028607730662828341970171321203064297095113654086364368255189962148624711786238675075598175327123829728744006446035013124227071 rfl
  have hInt19 : (-396861296784068253678569742344910704026303712769889456906096017734686006245083815431353013084274157323597992181177562184037505410721012397915140673360501458272452867780853 : Int) * 1099511627776 ≤ (-1212143671551 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 232508928745305087206881943011116174060394846512431950592725514660420345933284739342183468249622821097499712379026517214274487329454089150628083174731193553964986875772928 rfl
  have hBridge20 : (rup (-q11EdgeS005G032082P04AtanPositive.lo)) = N3.frac (-1212143671551) 1099511627776 := root129_rup_cert (-1212143671551 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P04AtanValue.lo = N3.frac (-1212143671553) (1099511627776) := by simp only [q11EdgeS005G032082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G032082P04AtanValue.hi = N3.frac (-1212143671551) (1099511627776) := by simp only [q11EdgeS005G032082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1212143671553 : Int) * 1099511627776 = (-1212143671553 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G032082P04AtanPositive.hi)) = q11EdgeS005G032082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1212143671551 : Int) * 1099511627776 = (-1212143671551 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G032082P04AtanPositive.lo)) = q11EdgeS005G032082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G032082P04 : EV := ⟨⟨((238883450561 : Rat) / 549755813888), ((477766901125 : Rat) / 1099511627776)⟩, ⟨((-25064763351 : Rat) / 274877906944), ((-100259053403 : Rat) / 1099511627776)⟩, ⟨((-1212143671553 : Rat) / 1099511627776), ((-1212143671551 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G032082P04AtU_exact : edge q11EdgeS005G032082P04U q11EdgeS005G032082Y = q11EdgeS005G032082P04 := by
  refine q11Edge082_exact q11EdgeS005G032082P04U q11EdgeS005G032082Y q11EdgeS005G032082P04LogArgument q11EdgeS005G032082P04AtanArgument q11EdgeS005G032082P04LogValue q11EdgeS005G032082P04AtanValue q11EdgeS005G032082P04
    q11EdgeS005G032082P04LogArgument_exact q11EdgeS005G032082P04AtanArgument_exact q11EdgeS005G032082P04LogValue_exact q11EdgeS005G032082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P04U = N3.frac (-4862430787045182520069) (5969507650572297845000) := by simp only [q11EdgeS005G032082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-4862430787045182520069 : Int) * 1 < (0 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G032082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082P04LogValue.lo = N3.frac (-25064763351) (137438953472) := by simp only [q11EdgeS005G032082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082P04LogValue.hi = N3.frac (-100259053403) (549755813888) := by simp only [q11EdgeS005G032082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-25064763351 : Int) * (274877906944 : Int) = (-25064763351 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.lo) = N3.frac (-25064763351) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-100259053403 : Int) * (1099511627776 : Int) = (-100259053403 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.hi) = N3.frac (-100259053403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082P04AtanValue.lo = N3.frac (-1212143671553) (1099511627776) := by simp only [q11EdgeS005G032082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082P04AtanValue.hi = N3.frac (-1212143671551) (1099511627776) := by simp only [q11EdgeS005G032082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-100259053403 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1199770681179 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1199770681179) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4862430787045182520069 : Int) * (-1199770681179 : Int) * (6563543073902032621528646942720000 : Int) = (5833801897558939720753567968081351 : Int) * 5969507650572297845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.hi) - (1 : Rat))) = N3.frac (5833801897558939720753567968081351) (6563543073902032621528646942720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (-1212143671553 : Int) * (44784000231318454022438912 : Int) = (-20345037705490451861109375 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082P04AtanValue.lo) = N3.frac (-20345037705490451861109375) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5833801897558939720753567968081351 : Int) * 44784000231318454022438912 + (-20345037705490451861109375 : Int) * 6563543073902032621528646942720000) * (6563543073902032621528646942720000 : Int) = (2852033171442259095989377968081351 : Int) * 6563543073902032621528646942720000 * 44784000231318454022438912 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P04AtanValue.lo)) = N3.frac (2852033171442259095989377968081351) (6563543073902032621528646942720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-25064763351 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-299942670295 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.lo) - (1 : Rat)) = N3.frac (-299942670295) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (328177153695101631076432347136000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4862430787045182520069 : Int) * (-299942670295 : Int) * (328177153695101631076432347136000 : Int) = (291690094878190107577030657530071 : Int) * 5969507650572297845000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.lo) - (1 : Rat))) = N3.frac (291690094878190107577030657530071) (328177153695101631076432347136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (-1212143671551 : Int) * (44784000231318454022438912 : Int) = (-20345037705456883170890625 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082P04AtanValue.hi) = N3.frac (-20345037705456883170890625) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (328177153695101631076432347136000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (328177153695101631076432347136000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((291690094878190107577030657530071 : Int) * 44784000231318454022438912 + (-20345037705456883170890625 : Int) * 328177153695101631076432347136000) * (328177153695101631076432347136000 : Int) = (142601658572602067700744157530071 : Int) * 328177153695101631076432347136000 * 44784000231318454022438912 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P04AtanValue.hi)) = N3.frac (142601658572602067700744157530071) (328177153695101631076432347136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6563543073902032621528646942720000 : Nat) := by decide +kernel
  have hInt79 : (477766901122 : Int) * 6563543073902032621528646942720000 ≤ (2852033171442259095989377968081351 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2852033171442259095989377968081351 : Int) * 1099511627776 < ((477766901122 : Int)+1) * 6563543073902032621528646942720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P04AtanValue.lo))) = N3.frac (477766901122) 1099511627776 := root129_rdn_cert (477766901122 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (328177153695101631076432347136000 : Nat) := by decide +kernel
  have hInt83 : ((477766901125 : Int)-1) * 328177153695101631076432347136000 < (142601658572602067700744157530071 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (142601658572602067700744157530071 : Int) * 1099511627776 ≤ (477766901125 : Int) * 328177153695101631076432347136000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P04AtanValue.hi))) = N3.frac (477766901125) 1099511627776 := root129_rup_cert (477766901125 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082P04.g.lo = N3.frac (238883450561) (549755813888) := by simp only [q11EdgeS005G032082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (477766901122 : Int) * 549755813888 = (238883450561 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P04AtanValue.lo))) = q11EdgeS005G032082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082P04.g.hi = N3.frac (477766901125) (1099511627776) := by simp only [q11EdgeS005G032082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (477766901125 : Int) * 1099511627776 = (477766901125 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P04AtanValue.hi))) = q11EdgeS005G032082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082P04.l.lo = N3.frac (-25064763351) (274877906944) := by simp only [q11EdgeS005G032082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-25064763351 : Int) * 274877906944 = (-25064763351 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.lo) = q11EdgeS005G032082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082P04.l.hi = N3.frac (-100259053403) (1099511627776) := by simp only [q11EdgeS005G032082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-100259053403 : Int) * 1099511627776 = (-100259053403 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P04LogValue.hi) = q11EdgeS005G032082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082P04.a.lo = N3.frac (-1212143671553) (1099511627776) := by simp only [q11EdgeS005G032082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1212143671553 : Int) * 1099511627776 = (-1212143671553 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082P04AtanValue.lo = q11EdgeS005G032082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082P04.a.hi = N3.frac (-1212143671551) (1099511627776) := by simp only [q11EdgeS005G032082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1212143671551 : Int) * 1099511627776 = (-1212143671551 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082P04AtanValue.hi = q11EdgeS005G032082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082P04_exact : edge (q11EdgeS005G032082X - pinnedEdge 4) q11EdgeS005G032082Y = q11EdgeS005G032082P04 := by
  rw [q11EdgeS005G032082P04U_exact]
  exact q11EdgeS005G032082P04AtU_exact

end Li2Lean.P0.Q11Data
end
