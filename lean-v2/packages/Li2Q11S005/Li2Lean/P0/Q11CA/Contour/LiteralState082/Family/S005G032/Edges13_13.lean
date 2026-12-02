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

def q11EdgeS005G032082F04U : Rat := ((26477484378459381166181 : Rat) / 5969507650572297845000)
def q11EdgeS005G032082F04LogArgument : Rat := ((707108354025633799612213629896677815538124761 : Rat) / 35635021590241195227939553323391644025000000)
def q11EdgeS005G032082F04AtanArgument : Rat := ((26477484378459381166181 : Rat) / 2459913619230000000000)
theorem q11EdgeS005G032082F04U_exact : q11EdgeS005G032082X + frequencyEdge 4 = q11EdgeS005G032082F04U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 2 + (9 : Int) * 5969507650572297845000) * (5969507650572297845000 : Int) = (26477484378459381166181 : Int) * 5969507650572297845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X + frequencyEdge 4) = N3.frac (26477484378459381166181) (5969507650572297845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082F04U = N3.frac (26477484378459381166181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (26477484378459381166181 : Int) * 5969507650572297845000 = (26477484378459381166181 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X + frequencyEdge 4) = q11EdgeS005G032082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082F04LogArgument_exact : q11EdgeS005G032082F04U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082F04LogArgument := by
  have hBridge1 : q11EdgeS005G032082F04U = N3.frac (26477484378459381166181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26477484378459381166181 : Int) * (26477484378459381166181 : Int) * (35635021590241195227939553323391644025000000 : Int) = (701057179011560562186420729896677815538124761 : Int) * 5969507650572297845000 * 5969507650572297845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F04U * q11EdgeS005G032082F04U) = N3.frac (701057179011560562186420729896677815538124761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04U ^ 2) = (q11EdgeS005G032082F04U * q11EdgeS005G032082F04U) := pow_two q11EdgeS005G032082F04U
  have hBridge8 : (q11EdgeS005G032082F04U ^ 2) = N3.frac (701057179011560562186420729896677815538124761) (35635021590241195227939553323391644025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((701057179011560562186420729896677815538124761 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 35635021590241195227939553323391644025000000) * (35635021590241195227939553323391644025000000 : Int) = (707108354025633799612213629896677815538124761 : Int) * 35635021590241195227939553323391644025000000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082F04U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (707108354025633799612213629896677815538124761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082F04LogArgument = N3.frac (707108354025633799612213629896677815538124761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (707108354025633799612213629896677815538124761 : Int) * 35635021590241195227939553323391644025000000 = (707108354025633799612213629896677815538124761 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082F04U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082F04AtanArgument_exact : q11EdgeS005G032082F04U / q11EdgeS005G032082Y = q11EdgeS005G032082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G032082F04U = N3.frac (26477484378459381166181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26477484378459381166181 : Int) * 5213543799626461 * (2459913619230000000000 : Int) = (26477484378459381166181 : Int) * 5969507650572297845000 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F04U / q11EdgeS005G032082Y) = N3.frac (26477484378459381166181) (2459913619230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082F04AtanArgument = N3.frac (26477484378459381166181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (26477484378459381166181 : Int) * 2459913619230000000000 = (26477484378459381166181 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082F04U / q11EdgeS005G032082Y) = q11EdgeS005G032082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082F04LogK : Int := 4
def q11EdgeS005G032082F04LogDown : Rat := ((1363605630523 : Rat) / 1099511627776)
def q11EdgeS005G032082F04LogUp : Rat := ((340901407631 : Rat) / 274877906944)
def q11EdgeS005G032082F04LogY : Rat := ((264094002747 : Rat) / 2463117258299)
theorem q11EdgeS005G032082F04LogK_exact : logRed q11EdgeS005G032082F04LogArgument = q11EdgeS005G032082F04LogK := by
  have hBridge1 : q11EdgeS005G032082F04LogArgument = N3.frac (707108354025633799612213629896677815538124761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35635021590241195227939553323391644025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-2773566789849131158946130918445579803083159 : Int) * 707108354025633799612213629896677815538124761 + (55036089779933416765897391097303486756328680 : Int) * 35635021590241195227939553323391644025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082F04LogArgument.num = (707108354025633799612213629896677815538124761 : Int) ∧ q11EdgeS005G032082F04LogArgument.den = (35635021590241195227939553323391644025000000 : Nat) := N3.canonical hInt2 (-2773566789849131158946130918445579803083159) (55036089779933416765897391097303486756328680) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 707108354025633799612213629896677815538124761 := by decide +kernel
  have hInt6 : (707108354025633799612213629896677815538124761 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 707108354025633799612213629896677815538124761 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35635021590241195227939553323391644025000000 := by decide +kernel
  have hInt9 : (35635021590241195227939553323391644025000000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 35635021590241195227939553323391644025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (570160345443859123647032853174266304400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (707108354025633799612213629896677815538124761 : Int) * 1 * (570160345443859123647032853174266304400000000 : Int) = (707108354025633799612213629896677815538124761 : Int) * 35635021590241195227939553323391644025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082F04LogArgument / pow2z (4 : Int)) = N3.frac (707108354025633799612213629896677815538124761) (570160345443859123647032853174266304400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (570160345443859123647032853174266304400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (707108354025633799612213629896677815538124761 : Int) * 3 ≤ (4 : Int) * 570160345443859123647032853174266304400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G032082F04LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (570160345443859123647032853174266304400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 570160345443859123647032853174266304400000000 ≤ (707108354025633799612213629896677815538124761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 707108354025633799612213629896677815538124761 : Int) - (Nat.log2 35635021590241195227939553323391644025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G032082F04LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G032082F04LogDown_exact : rdn (q11EdgeS005G032082F04LogArgument / pow2z q11EdgeS005G032082F04LogK) = q11EdgeS005G032082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G032082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G032082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F04LogArgument = N3.frac (707108354025633799612213629896677815538124761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (570160345443859123647032853174266304400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (707108354025633799612213629896677815538124761 : Int) * 1 * (570160345443859123647032853174266304400000000 : Int) = (707108354025633799612213629896677815538124761 : Int) * 35635021590241195227939553323391644025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F04LogArgument / pow2z q11EdgeS005G032082F04LogK) = N3.frac (707108354025633799612213629896677815538124761) (570160345443859123647032853174266304400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (570160345443859123647032853174266304400000000 : Nat) := by decide +kernel
  have hInt17 : (1363605630523 : Int) * 570160345443859123647032853174266304400000000 ≤ (707108354025633799612213629896677815538124761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (707108354025633799612213629896677815538124761 : Int) * 1099511627776 < ((1363605630523 : Int)+1) * 570160345443859123647032853174266304400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G032082F04LogArgument / pow2z q11EdgeS005G032082F04LogK)) = N3.frac (1363605630523) 1099511627776 := root129_rdn_cert (1363605630523 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082F04LogDown = N3.frac (1363605630523) (1099511627776) := by simp only [q11EdgeS005G032082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1363605630523 : Int) * 1099511627776 = (1363605630523 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G032082F04LogArgument / pow2z q11EdgeS005G032082F04LogK)) = q11EdgeS005G032082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082F04LogUp_exact : rup (q11EdgeS005G032082F04LogArgument / pow2z q11EdgeS005G032082F04LogK) = q11EdgeS005G032082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G032082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G032082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F04LogArgument = N3.frac (707108354025633799612213629896677815538124761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (570160345443859123647032853174266304400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (707108354025633799612213629896677815538124761 : Int) * 1 * (570160345443859123647032853174266304400000000 : Int) = (707108354025633799612213629896677815538124761 : Int) * 35635021590241195227939553323391644025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F04LogArgument / pow2z q11EdgeS005G032082F04LogK) = N3.frac (707108354025633799612213629896677815538124761) (570160345443859123647032853174266304400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (570160345443859123647032853174266304400000000 : Nat) := by decide +kernel
  have hInt17 : ((1363605630524 : Int)-1) * 570160345443859123647032853174266304400000000 < (707108354025633799612213629896677815538124761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (707108354025633799612213629896677815538124761 : Int) * 1099511627776 ≤ (1363605630524 : Int) * 570160345443859123647032853174266304400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G032082F04LogArgument / pow2z q11EdgeS005G032082F04LogK)) = N3.frac (1363605630524) 1099511627776 := root129_rup_cert (1363605630524 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082F04LogUp = N3.frac (340901407631) (274877906944) := by simp only [q11EdgeS005G032082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1363605630524 : Int) * 274877906944 = (340901407631 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G032082F04LogArgument / pow2z q11EdgeS005G032082F04LogK)) = q11EdgeS005G032082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082F04LogY_exact : logCoordinate q11EdgeS005G032082F04LogDown = q11EdgeS005G032082F04LogY := by
  have hBridge1 : q11EdgeS005G032082F04LogDown = N3.frac (1363605630523) (1099511627776) := by simp only [q11EdgeS005G032082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1363605630523 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (264094002747 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082F04LogDown - (1 : Rat)) = N3.frac (264094002747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1363605630523 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2463117258299 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082F04LogDown + (1 : Rat)) = N3.frac (2463117258299) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (264094002747 : Int) * 1099511627776 * (2463117258299 : Int) = (264094002747 : Int) * 1099511627776 * (2463117258299 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082F04LogDown - (1 : Rat)) / (q11EdgeS005G032082F04LogDown + (1 : Rat))) = N3.frac (264094002747) (2463117258299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082F04LogDown = ((q11EdgeS005G032082F04LogDown - (1 : Rat)) / (q11EdgeS005G032082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082F04LogDown = N3.frac (264094002747) (2463117258299) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (264094002747 : Int) * 2463117258299 = (264094002747 : Int) * 2463117258299 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082F04LogDown = q11EdgeS005G032082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082F04LogH0 : Rat := ((3176758260738038709427659386180833567699857381135819289522098985180504723962758956564481752614705617987691316294666710820308652 : Rat) / 3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385)
def q11EdgeS005G032082F04LogH1 : Rat := ((525232248400888119222305901870543319497683933068824823747834494895571318805496072650725634102320105089 : Rat) / 1564813851778549371150862576675987679281696734161246175421295874434150933908013492258348761835275909155)
def q11EdgeS005G032082F04LogH2 : Rat := ((17337432717051321854461782727716544876133136941892893349103073930394866521952 : Rat) / 85974815542469418574115790734573817759455671565875431692927714565773323077385)
def q11EdgeS005G032082F04LogH3 : Rat := ((408540530665186151363834776828002316829572914461255 : Rat) / 2834203786920861736814863170053241382709331715623677)
def q11EdgeS005G032082F04LogH4 : Rat := ((67364123690016601520021492 : Rat) / 600627716184907885752966699)
def q11EdgeS005G032082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082F04LogP1 : Rat := ((69745642286932443546009 : Rat) / 6066946628130382684373401)
def q11EdgeS005G032082F04LogP2 : Rat := ((4864454618016739053820535644839641838099828081 : Rat) / 36807841388582619958634586624068069905315996306801)
def q11EdgeS005G032082F04LogP3 : Rat := ((339274511709212082121396564468161257228248192353215151540380913678729 : Rat) / 223311209201219269023677378531360565608975770300975147254357700170839800201)
def q11EdgeS005G032082F04LogP4 : Rat := ((23662918730744378659316790517470414006589432734163403848491665343752896238839671401756142561 : Rat) / 1354817187687055732598149417035487168209261241698048636728394696479784358361916443513721871718853601)
def q11EdgeS005G032082F04LogP5 : Rat := ((1650385465259250920328259206510325102387293761245669248039886536240337811669797225797475613456203779685476166589049 : Rat) / 8219603568571070597900272455896881943538450019400220069225601811391593321672391515038019849840298829001282514523136737467001)
def q11EdgeS005G032082F04LogP6 : Rat := ((115107194295524286217039101520997315713479103460381351326461607871282852711043670736803334164553385959356179553047990314415962859827055441 : Rat) / 49867896154910717520036484278000595242522352463880730916774645019403280430221041677147279932120943373295846341798967134092046418358032732717599640401)
theorem q11EdgeS005G032082F04LogH6_exact : hsum (q11EdgeS005G032082F04LogY ^ 2) 6 0 = q11EdgeS005G032082F04LogH6 := by
  have hBridge1 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge8 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082F04LogH5_exact : hsum (q11EdgeS005G032082F04LogY ^ 2) 5 1 = q11EdgeS005G032082F04LogH5 := by
  have hBridge1 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge8 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (69745642286932443546009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6066946628130382684373401 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH6)) = q11EdgeS005G032082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F04LogY ^ 2) 5 0 q11EdgeS005G032082F04LogH6 q11EdgeS005G032082F04LogH5 q11EdgeS005G032082F04LogH6_exact hBridge32
theorem q11EdgeS005G032082F04LogH4_exact : hsum (q11EdgeS005G032082F04LogY ^ 2) 4 2 = q11EdgeS005G032082F04LogH4 := by
  have hBridge1 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge8 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F04LogH4 = N3.frac (67364123690016601520021492) (600627716184907885752966699) := by simp only [q11EdgeS005G032082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66736412909434209528107411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (69745642286932443546009 : Int) * (1 : Int) * (66736412909434209528107411 : Int) = (69745642286932443546009 : Int) * 6066946628130382684373401 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH5) = N3.frac (69745642286932443546009) (66736412909434209528107411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66736412909434209528107411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (600627716184907885752966699 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66736412909434209528107411 + (69745642286932443546009 : Int) * 9) * (600627716184907885752966699 : Int) = (67364123690016601520021492 : Int) * 9 * 66736412909434209528107411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH5)) = N3.frac (67364123690016601520021492) (600627716184907885752966699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (600627716184907885752966699 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (600627716184907885752966699 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67364123690016601520021492 : Int) * 600627716184907885752966699 = (67364123690016601520021492 : Int) * 600627716184907885752966699 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH5)) = q11EdgeS005G032082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F04LogY ^ 2) 4 1 q11EdgeS005G032082F04LogH5 q11EdgeS005G032082F04LogH4 q11EdgeS005G032082F04LogH5_exact hBridge32
theorem q11EdgeS005G032082F04LogH3_exact : hsum (q11EdgeS005G032082F04LogY ^ 2) 3 3 = q11EdgeS005G032082F04LogH3 := by
  have hBridge1 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge8 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F04LogH3 = N3.frac (408540530665186151363834776828002316829572914461255) (2834203786920861736814863170053241382709331715623677) := by simp only [q11EdgeS005G032082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F04LogH4 = N3.frac (67364123690016601520021492) (600627716184907885752966699) := by simp only [q11EdgeS005G032082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (600627716184907885752966699 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (404886255274408819544980452864748768958475959374811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (69745642286932443546009 : Int) * (67364123690016601520021492 : Int) * (404886255274408819544980452864748768958475959374811 : Int) = (522039341539618831264903423321935410156707869492 : Int) * 6066946628130382684373401 * 600627716184907885752966699 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH4) = N3.frac (522039341539618831264903423321935410156707869492) (404886255274408819544980452864748768958475959374811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (404886255274408819544980452864748768958475959374811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2834203786920861736814863170053241382709331715623677 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 404886255274408819544980452864748768958475959374811 + (522039341539618831264903423321935410156707869492 : Int) * 7) * (2834203786920861736814863170053241382709331715623677 : Int) = (408540530665186151363834776828002316829572914461255 : Int) * 7 * 404886255274408819544980452864748768958475959374811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH4)) = N3.frac (408540530665186151363834776828002316829572914461255) (2834203786920861736814863170053241382709331715623677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2834203786920861736814863170053241382709331715623677 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2834203786920861736814863170053241382709331715623677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (408540530665186151363834776828002316829572914461255 : Int) * 2834203786920861736814863170053241382709331715623677 = (408540530665186151363834776828002316829572914461255 : Int) * 2834203786920861736814863170053241382709331715623677 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH4)) = q11EdgeS005G032082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F04LogY ^ 2) 3 2 q11EdgeS005G032082F04LogH4 q11EdgeS005G032082F04LogH3 q11EdgeS005G032082F04LogH4_exact hBridge32
theorem q11EdgeS005G032082F04LogH2_exact : hsum (q11EdgeS005G032082F04LogY ^ 2) 2 4 = q11EdgeS005G032082F04LogH2 := by
  have hBridge1 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge8 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F04LogH2 = N3.frac (17337432717051321854461782727716544876133136941892893349103073930394866521952) (85974815542469418574115790734573817759455671565875431692927714565773323077385) := by simp only [q11EdgeS005G032082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F04LogH3 = N3.frac (408540530665186151363834776828002316829572914461255) (2834203786920861736814863170053241382709331715623677) := by simp only [q11EdgeS005G032082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2834203786920861736814863170053241382709331715623677 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17194963108493883714823158146914763551891134313175086338585542913154664615477 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (69745642286932443546009 : Int) * (408540530665186151363834776828002316829572914461255 : Int) * (17194963108493883714823158146914763551891134313175086338585542913154664615477 : Int) = (28493921711487627927724916160356264848400525743561402103506203448040381295 : Int) * 6066946628130382684373401 * 2834203786920861736814863170053241382709331715623677 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH3) = N3.frac (28493921711487627927724916160356264848400525743561402103506203448040381295) (17194963108493883714823158146914763551891134313175086338585542913154664615477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17194963108493883714823158146914763551891134313175086338585542913154664615477 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (85974815542469418574115790734573817759455671565875431692927714565773323077385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17194963108493883714823158146914763551891134313175086338585542913154664615477 + (28493921711487627927724916160356264848400525743561402103506203448040381295 : Int) * 5) * (85974815542469418574115790734573817759455671565875431692927714565773323077385 : Int) = (17337432717051321854461782727716544876133136941892893349103073930394866521952 : Int) * 5 * 17194963108493883714823158146914763551891134313175086338585542913154664615477 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH3)) = N3.frac (17337432717051321854461782727716544876133136941892893349103073930394866521952) (85974815542469418574115790734573817759455671565875431692927714565773323077385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85974815542469418574115790734573817759455671565875431692927714565773323077385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85974815542469418574115790734573817759455671565875431692927714565773323077385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17337432717051321854461782727716544876133136941892893349103073930394866521952 : Int) * 85974815542469418574115790734573817759455671565875431692927714565773323077385 = (17337432717051321854461782727716544876133136941892893349103073930394866521952 : Int) * 85974815542469418574115790734573817759455671565875431692927714565773323077385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH3)) = q11EdgeS005G032082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F04LogY ^ 2) 2 3 q11EdgeS005G032082F04LogH3 q11EdgeS005G032082F04LogH2 q11EdgeS005G032082F04LogH3_exact hBridge32
theorem q11EdgeS005G032082F04LogH1_exact : hsum (q11EdgeS005G032082F04LogY ^ 2) 1 5 = q11EdgeS005G032082F04LogH1 := by
  have hBridge1 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge8 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F04LogH1 = N3.frac (525232248400888119222305901870543319497683933068824823747834494895571318805496072650725634102320105089) (1564813851778549371150862576675987679281696734161246175421295874434150933908013492258348761835275909155) := by simp only [q11EdgeS005G032082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F04LogH2 = N3.frac (17337432717051321854461782727716544876133136941892893349103073930394866521952) (85974815542469418574115790734573817759455671565875431692927714565773323077385) := by simp only [q11EdgeS005G032082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85974815542469418574115790734573817759455671565875431692927714565773323077385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (521604617259516457050287525558662559760565578053748725140431958144716977969337830752782920611758636385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (69745642286932443546009 : Int) * (17337432717051321854461782727716544876133136941892893349103073930394866521952 : Int) * (521604617259516457050287525558662559760565578053748725140431958144716977969337830752782920611758636385 : Int) = (1209210380457220724006125437293586579039451671692032869134178916951446945386080632647571163520489568 : Int) * 6066946628130382684373401 * 85974815542469418574115790734573817759455671565875431692927714565773323077385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH2) = N3.frac (1209210380457220724006125437293586579039451671692032869134178916951446945386080632647571163520489568) (521604617259516457050287525558662559760565578053748725140431958144716977969337830752782920611758636385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (521604617259516457050287525558662559760565578053748725140431958144716977969337830752782920611758636385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1564813851778549371150862576675987679281696734161246175421295874434150933908013492258348761835275909155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 521604617259516457050287525558662559760565578053748725140431958144716977969337830752782920611758636385 + (1209210380457220724006125437293586579039451671692032869134178916951446945386080632647571163520489568 : Int) * 3) * (1564813851778549371150862576675987679281696734161246175421295874434150933908013492258348761835275909155 : Int) = (525232248400888119222305901870543319497683933068824823747834494895571318805496072650725634102320105089 : Int) * 3 * 521604617259516457050287525558662559760565578053748725140431958144716977969337830752782920611758636385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH2)) = N3.frac (525232248400888119222305901870543319497683933068824823747834494895571318805496072650725634102320105089) (1564813851778549371150862576675987679281696734161246175421295874434150933908013492258348761835275909155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1564813851778549371150862576675987679281696734161246175421295874434150933908013492258348761835275909155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1564813851778549371150862576675987679281696734161246175421295874434150933908013492258348761835275909155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (525232248400888119222305901870543319497683933068824823747834494895571318805496072650725634102320105089 : Int) * 1564813851778549371150862576675987679281696734161246175421295874434150933908013492258348761835275909155 = (525232248400888119222305901870543319497683933068824823747834494895571318805496072650725634102320105089 : Int) * 1564813851778549371150862576675987679281696734161246175421295874434150933908013492258348761835275909155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH2)) = q11EdgeS005G032082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F04LogY ^ 2) 1 4 q11EdgeS005G032082F04LogH2 q11EdgeS005G032082F04LogH1 q11EdgeS005G032082F04LogH2_exact hBridge32
theorem q11EdgeS005G032082F04LogH0_exact : hsum (q11EdgeS005G032082F04LogY ^ 2) 0 6 = q11EdgeS005G032082F04LogH0 := by
  have hBridge1 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge8 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F04LogH0 = N3.frac (3176758260738038709427659386180833567699857381135819289522098985180504723962758956564481752614705617987691316294666710820308652) (3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385) := by simp only [q11EdgeS005G032082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F04LogH1 = N3.frac (525232248400888119222305901870543319497683933068824823747834494895571318805496072650725634102320105089) (1564813851778549371150862576675987679281696734161246175421295874434150933908013492258348761835275909155) := by simp only [q11EdgeS005G032082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1564813851778549371150862576675987679281696734161246175421295874434150933908013492258348761835275909155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (69745642286932443546009 : Int) * (525232248400888119222305901870543319497683933068824823747834494895571318805496072650725634102320105089 : Int) * (3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 : Int) = (12210886838176529236054490660534019437554123666734562870242287794741295118888223274844110426190568822197548203259066895513267 : Int) * 6066946628130382684373401 * 1564813851778549371150862576675987679281696734161246175421295874434150933908013492258348761835275909155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH1) = N3.frac (12210886838176529236054490660534019437554123666734562870242287794741295118888223274844110426190568822197548203259066895513267) (3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 + (12210886838176529236054490660534019437554123666734562870242287794741295118888223274844110426190568822197548203259066895513267 : Int) * 1) * (3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 : Int) = (3176758260738038709427659386180833567699857381135819289522098985180504723962758956564481752614705617987691316294666710820308652 : Int) * 1 * 3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH1)) = N3.frac (3176758260738038709427659386180833567699857381135819289522098985180504723962758956564481752614705617987691316294666710820308652) (3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3176758260738038709427659386180833567699857381135819289522098985180504723962758956564481752614705617987691316294666710820308652 : Int) * 3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 = (3176758260738038709427659386180833567699857381135819289522098985180504723962758956564481752614705617987691316294666710820308652 : Int) * 3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082F04LogY ^ 2) * q11EdgeS005G032082F04LogH1)) = q11EdgeS005G032082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F04LogY ^ 2) 0 5 q11EdgeS005G032082F04LogH1 q11EdgeS005G032082F04LogH0 q11EdgeS005G032082F04LogH1_exact hBridge32
theorem q11EdgeS005G032082F04LogP0_exact : (q11EdgeS005G032082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082F04LogP0 := by
  have hBridge1 : q11EdgeS005G032082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082F04LogP1_exact : (q11EdgeS005G032082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082F04LogP1 := by
  have hBridge1 : q11EdgeS005G032082F04LogP1 = N3.frac (69745642286932443546009) (6066946628130382684373401) := by simp only [q11EdgeS005G032082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge10 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (69745642286932443546009 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 1 * 6066946628130382684373401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F04LogP0 * (q11EdgeS005G032082F04LogY ^ 2)) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (69745642286932443546009 : Int) * 6066946628130382684373401 = (69745642286932443546009 : Int) * 6066946628130382684373401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F04LogP0 * (q11EdgeS005G032082F04LogY ^ 2)) = q11EdgeS005G032082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F04LogY ^ 2) 0 q11EdgeS005G032082F04LogP0 q11EdgeS005G032082F04LogP1 q11EdgeS005G032082F04LogP0_exact hBridge19
theorem q11EdgeS005G032082F04LogP2_exact : (q11EdgeS005G032082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082F04LogP2 := by
  have hBridge1 : q11EdgeS005G032082F04LogP2 = N3.frac (4864454618016739053820535644839641838099828081) (36807841388582619958634586624068069905315996306801) := by simp only [q11EdgeS005G032082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F04LogP1 = N3.frac (69745642286932443546009) (6066946628130382684373401) := by simp only [q11EdgeS005G032082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge10 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge9.trans hBridge8
  have hInt11 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (36807841388582619958634586624068069905315996306801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (69745642286932443546009 : Int) * (69745642286932443546009 : Int) * (36807841388582619958634586624068069905315996306801 : Int) = (4864454618016739053820535644839641838099828081 : Int) * 6066946628130382684373401 * 6066946628130382684373401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F04LogP1 * (q11EdgeS005G032082F04LogY ^ 2)) = N3.frac (4864454618016739053820535644839641838099828081) (36807841388582619958634586624068069905315996306801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36807841388582619958634586624068069905315996306801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (36807841388582619958634586624068069905315996306801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4864454618016739053820535644839641838099828081 : Int) * 36807841388582619958634586624068069905315996306801 = (4864454618016739053820535644839641838099828081 : Int) * 36807841388582619958634586624068069905315996306801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F04LogP1 * (q11EdgeS005G032082F04LogY ^ 2)) = q11EdgeS005G032082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F04LogY ^ 2) 1 q11EdgeS005G032082F04LogP1 q11EdgeS005G032082F04LogP2 q11EdgeS005G032082F04LogP1_exact hBridge19
theorem q11EdgeS005G032082F04LogP3_exact : (q11EdgeS005G032082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082F04LogP3 := by
  have hBridge1 : q11EdgeS005G032082F04LogP3 = N3.frac (339274511709212082121396564468161257228248192353215151540380913678729) (223311209201219269023677378531360565608975770300975147254357700170839800201) := by simp only [q11EdgeS005G032082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F04LogP2 = N3.frac (4864454618016739053820535644839641838099828081) (36807841388582619958634586624068069905315996306801) := by simp only [q11EdgeS005G032082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge10 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge9.trans hBridge8
  have hInt11 : (36807841388582619958634586624068069905315996306801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (223311209201219269023677378531360565608975770300975147254357700170839800201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4864454618016739053820535644839641838099828081 : Int) * (69745642286932443546009 : Int) * (223311209201219269023677378531360565608975770300975147254357700170839800201 : Int) = (339274511709212082121396564468161257228248192353215151540380913678729 : Int) * 36807841388582619958634586624068069905315996306801 * 6066946628130382684373401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F04LogP2 * (q11EdgeS005G032082F04LogY ^ 2)) = N3.frac (339274511709212082121396564468161257228248192353215151540380913678729) (223311209201219269023677378531360565608975770300975147254357700170839800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (223311209201219269023677378531360565608975770300975147254357700170839800201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (223311209201219269023677378531360565608975770300975147254357700170839800201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (339274511709212082121396564468161257228248192353215151540380913678729 : Int) * 223311209201219269023677378531360565608975770300975147254357700170839800201 = (339274511709212082121396564468161257228248192353215151540380913678729 : Int) * 223311209201219269023677378531360565608975770300975147254357700170839800201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F04LogP2 * (q11EdgeS005G032082F04LogY ^ 2)) = q11EdgeS005G032082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F04LogY ^ 2) 2 q11EdgeS005G032082F04LogP2 q11EdgeS005G032082F04LogP3 q11EdgeS005G032082F04LogP2_exact hBridge19
theorem q11EdgeS005G032082F04LogP4_exact : (q11EdgeS005G032082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082F04LogP4 := by
  have hBridge1 : q11EdgeS005G032082F04LogP4 = N3.frac (23662918730744378659316790517470414006589432734163403848491665343752896238839671401756142561) (1354817187687055732598149417035487168209261241698048636728394696479784358361916443513721871718853601) := by simp only [q11EdgeS005G032082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F04LogP3 = N3.frac (339274511709212082121396564468161257228248192353215151540380913678729) (223311209201219269023677378531360565608975770300975147254357700170839800201) := by simp only [q11EdgeS005G032082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge10 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge9.trans hBridge8
  have hInt11 : (223311209201219269023677378531360565608975770300975147254357700170839800201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1354817187687055732598149417035487168209261241698048636728394696479784358361916443513721871718853601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (339274511709212082121396564468161257228248192353215151540380913678729 : Int) * (69745642286932443546009 : Int) * (1354817187687055732598149417035487168209261241698048636728394696479784358361916443513721871718853601 : Int) = (23662918730744378659316790517470414006589432734163403848491665343752896238839671401756142561 : Int) * 223311209201219269023677378531360565608975770300975147254357700170839800201 * 6066946628130382684373401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F04LogP3 * (q11EdgeS005G032082F04LogY ^ 2)) = N3.frac (23662918730744378659316790517470414006589432734163403848491665343752896238839671401756142561) (1354817187687055732598149417035487168209261241698048636728394696479784358361916443513721871718853601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1354817187687055732598149417035487168209261241698048636728394696479784358361916443513721871718853601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1354817187687055732598149417035487168209261241698048636728394696479784358361916443513721871718853601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23662918730744378659316790517470414006589432734163403848491665343752896238839671401756142561 : Int) * 1354817187687055732598149417035487168209261241698048636728394696479784358361916443513721871718853601 = (23662918730744378659316790517470414006589432734163403848491665343752896238839671401756142561 : Int) * 1354817187687055732598149417035487168209261241698048636728394696479784358361916443513721871718853601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F04LogP3 * (q11EdgeS005G032082F04LogY ^ 2)) = q11EdgeS005G032082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F04LogY ^ 2) 3 q11EdgeS005G032082F04LogP3 q11EdgeS005G032082F04LogP4 q11EdgeS005G032082F04LogP3_exact hBridge19
theorem q11EdgeS005G032082F04LogP5_exact : (q11EdgeS005G032082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082F04LogP5 := by
  have hBridge1 : q11EdgeS005G032082F04LogP5 = N3.frac (1650385465259250920328259206510325102387293761245669248039886536240337811669797225797475613456203779685476166589049) (8219603568571070597900272455896881943538450019400220069225601811391593321672391515038019849840298829001282514523136737467001) := by simp only [q11EdgeS005G032082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F04LogP4 = N3.frac (23662918730744378659316790517470414006589432734163403848491665343752896238839671401756142561) (1354817187687055732598149417035487168209261241698048636728394696479784358361916443513721871718853601) := by simp only [q11EdgeS005G032082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge10 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge9.trans hBridge8
  have hInt11 : (1354817187687055732598149417035487168209261241698048636728394696479784358361916443513721871718853601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8219603568571070597900272455896881943538450019400220069225601811391593321672391515038019849840298829001282514523136737467001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23662918730744378659316790517470414006589432734163403848491665343752896238839671401756142561 : Int) * (69745642286932443546009 : Int) * (8219603568571070597900272455896881943538450019400220069225601811391593321672391515038019849840298829001282514523136737467001 : Int) = (1650385465259250920328259206510325102387293761245669248039886536240337811669797225797475613456203779685476166589049 : Int) * 1354817187687055732598149417035487168209261241698048636728394696479784358361916443513721871718853601 * 6066946628130382684373401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F04LogP4 * (q11EdgeS005G032082F04LogY ^ 2)) = N3.frac (1650385465259250920328259206510325102387293761245669248039886536240337811669797225797475613456203779685476166589049) (8219603568571070597900272455896881943538450019400220069225601811391593321672391515038019849840298829001282514523136737467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8219603568571070597900272455896881943538450019400220069225601811391593321672391515038019849840298829001282514523136737467001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8219603568571070597900272455896881943538450019400220069225601811391593321672391515038019849840298829001282514523136737467001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1650385465259250920328259206510325102387293761245669248039886536240337811669797225797475613456203779685476166589049 : Int) * 8219603568571070597900272455896881943538450019400220069225601811391593321672391515038019849840298829001282514523136737467001 = (1650385465259250920328259206510325102387293761245669248039886536240337811669797225797475613456203779685476166589049 : Int) * 8219603568571070597900272455896881943538450019400220069225601811391593321672391515038019849840298829001282514523136737467001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F04LogP4 * (q11EdgeS005G032082F04LogY ^ 2)) = q11EdgeS005G032082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F04LogY ^ 2) 4 q11EdgeS005G032082F04LogP4 q11EdgeS005G032082F04LogP5 q11EdgeS005G032082F04LogP4_exact hBridge19
theorem q11EdgeS005G032082F04LogP6_exact : (q11EdgeS005G032082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082F04LogP6 := by
  have hBridge1 : q11EdgeS005G032082F04LogP6 = N3.frac (115107194295524286217039101520997315713479103460381351326461607871282852711043670736803334164553385959356179553047990314415962859827055441) (49867896154910717520036484278000595242522352463880730916774645019403280430221041677147279932120943373295846341798967134092046418358032732717599640401) := by simp only [q11EdgeS005G032082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F04LogP5 = N3.frac (1650385465259250920328259206510325102387293761245669248039886536240337811669797225797475613456203779685476166589049) (8219603568571070597900272455896881943538450019400220069225601811391593321672391515038019849840298829001282514523136737467001) := by simp only [q11EdgeS005G032082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge10 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge9.trans hBridge8
  have hInt11 : (8219603568571070597900272455896881943538450019400220069225601811391593321672391515038019849840298829001282514523136737467001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49867896154910717520036484278000595242522352463880730916774645019403280430221041677147279932120943373295846341798967134092046418358032732717599640401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1650385465259250920328259206510325102387293761245669248039886536240337811669797225797475613456203779685476166589049 : Int) * (69745642286932443546009 : Int) * (49867896154910717520036484278000595242522352463880730916774645019403280430221041677147279932120943373295846341798967134092046418358032732717599640401 : Int) = (115107194295524286217039101520997315713479103460381351326461607871282852711043670736803334164553385959356179553047990314415962859827055441 : Int) * 8219603568571070597900272455896881943538450019400220069225601811391593321672391515038019849840298829001282514523136737467001 * 6066946628130382684373401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F04LogP5 * (q11EdgeS005G032082F04LogY ^ 2)) = N3.frac (115107194295524286217039101520997315713479103460381351326461607871282852711043670736803334164553385959356179553047990314415962859827055441) (49867896154910717520036484278000595242522352463880730916774645019403280430221041677147279932120943373295846341798967134092046418358032732717599640401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49867896154910717520036484278000595242522352463880730916774645019403280430221041677147279932120943373295846341798967134092046418358032732717599640401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (49867896154910717520036484278000595242522352463880730916774645019403280430221041677147279932120943373295846341798967134092046418358032732717599640401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (115107194295524286217039101520997315713479103460381351326461607871282852711043670736803334164553385959356179553047990314415962859827055441 : Int) * 49867896154910717520036484278000595242522352463880730916774645019403280430221041677147279932120943373295846341798967134092046418358032732717599640401 = (115107194295524286217039101520997315713479103460381351326461607871282852711043670736803334164553385959356179553047990314415962859827055441 : Int) * 49867896154910717520036484278000595242522352463880730916774645019403280430221041677147279932120943373295846341798967134092046418358032732717599640401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F04LogP5 * (q11EdgeS005G032082F04LogY ^ 2)) = q11EdgeS005G032082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F04LogY ^ 2) 5 q11EdgeS005G032082F04LogP5 q11EdgeS005G032082F04LogP6 q11EdgeS005G032082F04LogP5_exact hBridge19
def q11EdgeS005G032082F04LogPositive : QI := ⟨((3285181321429 : Rat) / 1099511627776), ((410647665179 : Rat) / 137438953472)⟩
theorem q11EdgeS005G032082F04LogPositive_exact : logPos q11EdgeS005G032082F04LogArgument q11EdgeS005G032082F04LogK = q11EdgeS005G032082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082F04LogArgument q11EdgeS005G032082F04LogK q11EdgeS005G032082F04LogDown q11EdgeS005G032082F04LogUp q11EdgeS005G032082F04LogY q11EdgeS005G032082F04LogH0 q11EdgeS005G032082F04LogP6 q11EdgeS005G032082F04LogPositive
    q11EdgeS005G032082F04LogDown_exact q11EdgeS005G032082F04LogUp_exact q11EdgeS005G032082F04LogY_exact q11EdgeS005G032082F04LogH0_exact q11EdgeS005G032082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F04LogDown = N3.frac (1363605630523) (1099511627776) := by simp only [q11EdgeS005G032082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082F04LogUp = N3.frac (340901407631) (274877906944) := by simp only [q11EdgeS005G032082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082F04LogY = N3.frac (264094002747) (2463117258299) := by simp only [q11EdgeS005G032082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082F04LogH0 = N3.frac (3176758260738038709427659386180833567699857381135819289522098985180504723962758956564481752614705617987691316294666710820308652) (3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385) := by simp only [q11EdgeS005G032082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082F04LogP6 = N3.frac (115107194295524286217039101520997315713479103460381351326461607871282852711043670736803334164553385959356179553047990314415962859827055441) (49867896154910717520036484278000595242522352463880730916774645019403280430221041677147279932120943373295846341798967134092046418358032732717599640401) := by simp only [q11EdgeS005G032082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1363605630523 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2463117258299 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2463117258299 ≤ (264094002747 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G032082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (264094002747 : Int) * (3176758260738038709427659386180833567699857381135819289522098985180504723962758956564481752614705617987691316294666710820308652 : Int) * (7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115 : Int) = (838962804837906537174980612731821394066875945685191285427144797709466126861067340600639097657659439909437683097711756188828047764675867044 : Int) * 2463117258299 * 3164547373899862180191604895520299548262303257469084726651856697385763428843870733289637642188515049165493768091407643924795385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogH0) = N3.frac (838962804837906537174980612731821394066875945685191285427144797709466126861067340600639097657659439909437683097711756188828047764675867044) (7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (838962804837906537174980612731821394066875945685191285427144797709466126861067340600639097657659439909437683097711756188828047764675867044 : Int) * (7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115 : Int) = (1677925609675813074349961225463642788133751891370382570854289595418932253722134681201278195315318879818875366195423512377656095529351734088 : Int) * 1 * 7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogH0)) = N3.frac (1677925609675813074349961225463642788133751891370382570854289595418932253722134681201278195315318879818875366195423512377656095529351734088) (7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (49867896154910717520036484278000595242522352463880730916774645019403280430221041677147279932120943373295846341798967134092046418358032732717599640401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (122830475654222930723083129753279844675251679782057633361462128388231583750292693358354820870031200865709897532816660770754810866688280325974672701688859432937899 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (264094002747 : Int) * (115107194295524286217039101520997315713479103460381351326461607871282852711043670736803334164553385959356179553047990314415962859827055441 : Int) * (122830475654222930723083129753279844675251679782057633361462128388231583750292693358354820870031200865709897532816660770754810866688280325974672701688859432937899 : Int) = (30399119686481653574007938715292676974215176614193049802878123962948610526284363576802303246852320861578362113234081186318198689203816355580375296427 : Int) * 2463117258299 * 49867896154910717520036484278000595242522352463880730916774645019403280430221041677147279932120943373295846341798967134092046418358032732717599640401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogP6) = N3.frac (30399119686481653574007938715292676974215176614193049802878123962948610526284363576802303246852320861578362113234081186318198689203816355580375296427) (122830475654222930723083129753279844675251679782057633361462128388231583750292693358354820870031200865709897532816660770754810866688280325974672701688859432937899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2463117258299 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (264094002747 : Int) * (264094002747 : Int) * (6066946628130382684373401 : Int) = (69745642286932443546009 : Int) * 2463117258299 * 2463117258299 := by decide +kernel
  have hBridge36 : (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) = N3.frac (69745642286932443546009) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G032082F04LogY ^ 2) = (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogY) := pow_two q11EdgeS005G032082F04LogY
  have hBridge38 : (q11EdgeS005G032082F04LogY ^ 2) = N3.frac (69745642286932443546009) (6066946628130382684373401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6066946628130382684373401 - (69745642286932443546009 : Int) * 1) * (6066946628130382684373401 : Int) = (5997200985843450240827392 : Int) * 1 * 6066946628130382684373401 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G032082F04LogY ^ 2)) = N3.frac (5997200985843450240827392) (6066946628130382684373401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (122830475654222930723083129753279844675251679782057633361462128388231583750292693358354820870031200865709897532816660770754810866688280325974672701688859432937899 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6066946628130382684373401 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (121418416023239625374215835634132248294209986578773634364861969365171476846673570732745717056421521458489116353788857804465936284200636617441194318549251373662208 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5997200985843450240827392 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (30399119686481653574007938715292676974215176614193049802878123962948610526284363576802303246852320861578362113234081186318198689203816355580375296427 : Int) * 6066946628130382684373401 * (121418416023239625374215835634132248294209986578773634364861969365171476846673570732745717056421521458489116353788857804465936284200636617441194318549251373662208 : Int) = (30399119686481653574007938715292676974215176614193049802878123962948610526284363576802303246852320861578362113234081186318198689203816355580375296427 : Int) * 122830475654222930723083129753279844675251679782057633361462128388231583750292693358354820870031200865709897532816660770754810866688280325974672701688859432937899 * (5997200985843450240827392 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogP6) / ((1 : Rat) - (q11EdgeS005G032082F04LogY ^ 2))) = N3.frac (30399119686481653574007938715292676974215176614193049802878123962948610526284363576802303246852320861578362113234081186318198689203816355580375296427) (121418416023239625374215835634132248294209986578773634364861969365171476846673570732745717056421521458489116353788857804465936284200636617441194318549251373662208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (121418416023239625374215835634132248294209986578773634364861969365171476846673570732745717056421521458489116353788857804465936284200636617441194318549251373662208 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (60709208011619812687107917817066124147104993289386817182430984682585738423336785366372858528210760729244558176894428902232968142100318308720597159274625686831104 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (30399119686481653574007938715292676974215176614193049802878123962948610526284363576802303246852320861578362113234081186318198689203816355580375296427 : Int) * (60709208011619812687107917817066124147104993289386817182430984682585738423336785366372858528210760729244558176894428902232968142100318308720597159274625686831104 : Int) = (30399119686481653574007938715292676974215176614193049802878123962948610526284363576802303246852320861578362113234081186318198689203816355580375296427 : Int) * 1 * 121418416023239625374215835634132248294209986578773634364861969365171476846673570732745717056421521458489116353788857804465936284200636617441194318549251373662208 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogP6) / ((1 : Rat) - (q11EdgeS005G032082F04LogY ^ 2)))) = N3.frac (30399119686481653574007938715292676974215176614193049802878123962948610526284363576802303246852320861578362113234081186318198689203816355580375296427) (60709208011619812687107917817066124147104993289386817182430984682585738423336785366372858528210760729244558176894428902232968142100318308720597159274625686831104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G032082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G032082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G032082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G032082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((340901407631 : Int) * 1099511627776 - (1363605630523 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G032082F04LogUp - q11EdgeS005G032082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1363605630523 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1363605630523 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1363605630523 : Int) = (1 : Int) * 1099511627776 * (1363605630523 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G032082F04LogUp - q11EdgeS005G032082F04LogDown) / q11EdgeS005G032082F04LogDown) = N3.frac (1) (1363605630523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (60709208011619812687107917817066124147104993289386817182430984682585738423336785366372858528210760729244558176894428902232968142100318308720597159274625686831104 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1677925609675813074349961225463642788133751891370382570854289595418932253722134681201278195315318879818875366195423512377656095529351734088 : Int) * 60709208011619812687107917817066124147104993289386817182430984682585738423336785366372858528210760729244558176894428902232968142100318308720597159274625686831104 - (30399119686481653574007938715292676974215176614193049802878123962948610526284363576802303246852320861578362113234081186318198689203816355580375296427 : Int) * 7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115) * (23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040 : Int) = (5031428560248175568790193954303441234346837266293211093198806778978523492284529641588132100846560519216370117057054077427482680495079079129096508719682141056144853 : Int) * 7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115 * 60709208011619812687107917817066124147104993289386817182430984682585738423336785366372858528210760729244558176894428902232968142100318308720597159274625686831104 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogP6) / ((1 : Rat) - (q11EdgeS005G032082F04LogY ^ 2))))) = N3.frac (5031428560248175568790193954303441234346837266293211093198806778978523492284529641588132100846560519216370117057054077427482680495079079129096508719682141056144853) (23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G032082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2229027279326784885839133106190725116408865205422775708697884474067259721086946713071208051048387802196422090349612725006074212523329024205916395790169800704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((5031428560248175568790193954303441234346837266293211093198806778978523492284529641588132100846560519216370117057054077427482680495079079129096508719682141056144853 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040) * (2229027279326784885839133106190725116408865205422775708697884474067259721086946713071208051048387802196422090349612725006074212523329024205916395790169800704000000000000000000000 : Int) = (6660010315500422594671821235400804848662731024463181304773126154042382526431103349082021706540505565556994452453581370116903981551442414015838789845137067995249252937257457171397 : Int) * 23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogP6) / ((1 : Rat) - (q11EdgeS005G032082F04LogY ^ 2))))) + ((q11EdgeS005G032082F04LogK : Rat) * L2.lo)) = N3.frac (6660010315500422594671821235400804848662731024463181304773126154042382526431103349082021706540505565556994452453581370116903981551442414015838789845137067995249252937257457171397) (2229027279326784885839133106190725116408865205422775708697884474067259721086946713071208051048387802196422090349612725006074212523329024205916395790169800704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (60709208011619812687107917817066124147104993289386817182430984682585738423336785366372858528210760729244558176894428902232968142100318308720597159274625686831104 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1677925609675813074349961225463642788133751891370382570854289595418932253722134681201278195315318879818875366195423512377656095529351734088 : Int) * 60709208011619812687107917817066124147104993289386817182430984682585738423336785366372858528210760729244558176894428902232968142100318308720597159274625686831104 + (30399119686481653574007938715292676974215176614193049802878123962948610526284363576802303246852320861578362113234081186318198689203816355580375296427 : Int) * 7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115) * (23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040 : Int) = (5031428560271582890948784827555427347157612627563356779191735427326739647736000071693371060800698292716446404120469416254672923008544092119783447313479030034393643 : Int) * 7794651251357528964647506556750626570415052629232148665663657122342662537608936255911138938294561962006612197977878525923613252445768150115 * 60709208011619812687107917817066124147104993289386817182430984682585738423336785366372858528210760729244558176894428902232968142100318308720597159274625686831104 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogP6) / ((1 : Rat) - (q11EdgeS005G032082F04LogY ^ 2))))) = N3.frac (5031428560271582890948784827555427347157612627563356779191735427326739647736000071693371060800698292716446404120469416254672923008544092119783447313479030034393643) (23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1363605630523 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((5031428560271582890948784827555427347157612627563356779191735427326739647736000071693371060800698292716446404120469416254672923008544092119783447313479030034393643 : Int) * 1363605630523 + (1 : Int) * 23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040) * (23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040 : Int) = (5031428560288723510319437531558772642942157656246846720792334924087487395819824305423723573444019651268555104608898981144820591795899026961847711617270309977582123 : Int) * 23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040 * 1363605630523 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogP6) / ((1 : Rat) - (q11EdgeS005G032082F04LogY ^ 2))))) + ((q11EdgeS005G032082F04LogUp - q11EdgeS005G032082F04LogDown) / q11EdgeS005G032082F04LogDown)) = N3.frac (5031428560288723510319437531558772642942157656246846720792334924087487395819824305423723573444019651268555104608898981144820591795899026961847711617270309977582123) (23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G032082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2229027279326784885839133106190725116408865205422775708697884474067259721086946713071208051048387802196422090349612725006074212523329024205916395790169800704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((5031428560288723510319437531558772642942157656246846720792334924087487395819824305423723573444019651268555104608898981144820591795899026961847711617270309977582123 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040) * (2229027279326784885839133106190725116408865205422775708697884474067259721086946713071208051048387802196422090349612725006074212523329024205916395790169800704000000000000000000000 : Int) = (6660010315504289547722695540896374642376631264731117768966476930216414699778217757598597854551655714093333181328292356754055178116425530961314365658089363214371852503267257467963 : Int) * 23373045084473627884536548359570457796635422416413924615235929102795509292984662366053550533361142880759154898104355127359692734708622548857429906320730889429975040 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogP6) / ((1 : Rat) - (q11EdgeS005G032082F04LogY ^ 2))))) + ((q11EdgeS005G032082F04LogUp - q11EdgeS005G032082F04LogDown) / q11EdgeS005G032082F04LogDown)) + ((q11EdgeS005G032082F04LogK : Rat) * L2.hi)) = N3.frac (6660010315504289547722695540896374642376631264731117768966476930216414699778217757598597854551655714093333181328292356754055178116425530961314365658089363214371852503267257467963) (2229027279326784885839133106190725116408865205422775708697884474067259721086946713071208051048387802196422090349612725006074212523329024205916395790169800704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2229027279326784885839133106190725116408865205422775708697884474067259721086946713071208051048387802196422090349612725006074212523329024205916395790169800704000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3285181321429 : Int) * 2229027279326784885839133106190725116408865205422775708697884474067259721086946713071208051048387802196422090349612725006074212523329024205916395790169800704000000000000000000000 ≤ (6660010315500422594671821235400804848662731024463181304773126154042382526431103349082021706540505565556994452453581370116903981551442414015838789845137067995249252937257457171397 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (6660010315500422594671821235400804848662731024463181304773126154042382526431103349082021706540505565556994452453581370116903981551442414015838789845137067995249252937257457171397 : Int) * 1099511627776 < ((3285181321429 : Int)+1) * 2229027279326784885839133106190725116408865205422775708697884474067259721086946713071208051048387802196422090349612725006074212523329024205916395790169800704000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogP6) / ((1 : Rat) - (q11EdgeS005G032082F04LogY ^ 2))))) + ((q11EdgeS005G032082F04LogK : Rat) * L2.lo))) = N3.frac (3285181321429) 1099511627776 := root129_rdn_cert (3285181321429 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2229027279326784885839133106190725116408865205422775708697884474067259721086946713071208051048387802196422090349612725006074212523329024205916395790169800704000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3285181321432 : Int)-1) * 2229027279326784885839133106190725116408865205422775708697884474067259721086946713071208051048387802196422090349612725006074212523329024205916395790169800704000000000000000000000 < (6660010315504289547722695540896374642376631264731117768966476930216414699778217757598597854551655714093333181328292356754055178116425530961314365658089363214371852503267257467963 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (6660010315504289547722695540896374642376631264731117768966476930216414699778217757598597854551655714093333181328292356754055178116425530961314365658089363214371852503267257467963 : Int) * 1099511627776 ≤ (3285181321432 : Int) * 2229027279326784885839133106190725116408865205422775708697884474067259721086946713071208051048387802196422090349612725006074212523329024205916395790169800704000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogP6) / ((1 : Rat) - (q11EdgeS005G032082F04LogY ^ 2))))) + ((q11EdgeS005G032082F04LogUp - q11EdgeS005G032082F04LogDown) / q11EdgeS005G032082F04LogDown)) + ((q11EdgeS005G032082F04LogK : Rat) * L2.hi))) = N3.frac (3285181321432) 1099511627776 := root129_rup_cert (3285181321432 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G032082F04LogPositive.lo = N3.frac (3285181321429) (1099511627776) := by simp only [q11EdgeS005G032082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G032082F04LogPositive.hi = N3.frac (410647665179) (137438953472) := by simp only [q11EdgeS005G032082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3285181321429 : Int) * 1099511627776 = (3285181321429 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogP6) / ((1 : Rat) - (q11EdgeS005G032082F04LogY ^ 2))))) + ((q11EdgeS005G032082F04LogK : Rat) * L2.lo))) = q11EdgeS005G032082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3285181321432 : Int) * 137438953472 = (410647665179 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082F04LogY * q11EdgeS005G032082F04LogP6) / ((1 : Rat) - (q11EdgeS005G032082F04LogY ^ 2))))) + ((q11EdgeS005G032082F04LogUp - q11EdgeS005G032082F04LogDown) / q11EdgeS005G032082F04LogDown)) + ((q11EdgeS005G032082F04LogK : Rat) * L2.hi))) = q11EdgeS005G032082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G032082F04LogValue : QI := ⟨((3285181321429 : Rat) / 1099511627776), ((410647665179 : Rat) / 137438953472)⟩
theorem q11EdgeS005G032082F04LogValue_exact : logI q11EdgeS005G032082F04LogArgument = q11EdgeS005G032082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082F04LogArgument q11EdgeS005G032082F04LogK q11EdgeS005G032082F04LogPositive q11EdgeS005G032082F04LogValue q11EdgeS005G032082F04LogK_exact q11EdgeS005G032082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F04LogArgument = N3.frac (707108354025633799612213629896677815538124761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35635021590241195227939553323391644025000000 < (707108354025633799612213629896677815538124761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082F04LogPositive.lo = N3.frac (3285181321429) (1099511627776) := by simp only [q11EdgeS005G032082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082F04LogPositive.hi = N3.frac (410647665179) (137438953472) := by simp only [q11EdgeS005G032082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082F04LogValue.lo = N3.frac (3285181321429) (1099511627776) := by simp only [q11EdgeS005G032082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082F04LogValue.hi = N3.frac (410647665179) (137438953472) := by simp only [q11EdgeS005G032082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3285181321429 : Int) * 1099511627776 = (3285181321429 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082F04LogPositive.lo = q11EdgeS005G032082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (410647665179 : Int) * 137438953472 = (410647665179 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082F04LogPositive.hi = q11EdgeS005G032082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082F04AtanMagnitude : Rat := ((26477484378459381166181 : Rat) / 2459913619230000000000)
def q11EdgeS005G032082F04AtanReduced : Rat := ((2459913619230000000000 : Rat) / 26477484378459381166181)
def q11EdgeS005G032082F04AtanRatio : Rat := ((2459913619230000000000 : Rat) / 26477484378459381166181)
def q11EdgeS005G032082F04AtanDown : Rat := ((51075540051 : Rat) / 549755813888)
def q11EdgeS005G032082F04AtanUp : Rat := ((102151080103 : Rat) / 1099511627776)
def q11EdgeS005G032082F04AtanIndex : Nat := 0
theorem q11EdgeS005G032082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082F04AtanArgument = q11EdgeS005G032082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082F04AtanArgument = N3.frac (26477484378459381166181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2459913619230000000000 ≤ (26477484378459381166181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G032082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G032082F04AtanMagnitude = N3.frac (26477484378459381166181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26477484378459381166181 : Int) * 2459913619230000000000 = (26477484378459381166181 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082F04AtanArgument = q11EdgeS005G032082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G032082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082F04AtanMagnitude = q11EdgeS005G032082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G032082F04AtanMagnitude = N3.frac (26477484378459381166181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 2459913619230000000000 < (26477484378459381166181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26477484378459381166181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26477484378459381166181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 2459913619230000000000 * (26477484378459381166181 : Int) = (2459913619230000000000 : Int) * 1 * (26477484378459381166181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082F04AtanMagnitude) = N3.frac (2459913619230000000000) (26477484378459381166181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082F04AtanReduced = N3.frac (2459913619230000000000) (26477484378459381166181) := by simp only [q11EdgeS005G032082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (26477484378459381166181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (26477484378459381166181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2459913619230000000000 : Int) * 26477484378459381166181 = (2459913619230000000000 : Int) * 26477484378459381166181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082F04AtanMagnitude) = q11EdgeS005G032082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082F04AtanIndex_exact : atIdx q11EdgeS005G032082F04AtanReduced = q11EdgeS005G032082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G032082F04AtanReduced = N3.frac (2459913619230000000000) (26477484378459381166181) := by simp only [q11EdgeS005G032082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (26477484378459381166181 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (2459913619230000000000 : Int) * 8 < (1 : Int) * 26477484378459381166181 := by decide +kernel
  have hBridge13 : q11EdgeS005G032082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G032082F04AtanIndex]
theorem q11EdgeS005G032082F04AtanRatio_exact : (q11EdgeS005G032082F04AtanReduced - (q11EdgeS005G032082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082F04AtanReduced * ((q11EdgeS005G032082F04AtanIndex : Rat) / 4)) = q11EdgeS005G032082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G032082F04AtanReduced = N3.frac (2459913619230000000000) (26477484378459381166181) := by simp only [q11EdgeS005G032082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G032082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G032082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G032082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26477484378459381166181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26477484378459381166181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2459913619230000000000 : Int) * 1 - (0 : Int) * 26477484378459381166181) * (26477484378459381166181 : Int) = (2459913619230000000000 : Int) * 26477484378459381166181 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082F04AtanReduced - ((q11EdgeS005G032082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2459913619230000000000) (26477484378459381166181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26477484378459381166181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2459913619230000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 26477484378459381166181 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082F04AtanReduced * ((q11EdgeS005G032082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082F04AtanReduced * ((q11EdgeS005G032082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26477484378459381166181 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26477484378459381166181 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2459913619230000000000 : Int) * 1 * (26477484378459381166181 : Int) = (2459913619230000000000 : Int) * 26477484378459381166181 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082F04AtanReduced - ((q11EdgeS005G032082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082F04AtanReduced * ((q11EdgeS005G032082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2459913619230000000000) (26477484378459381166181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082F04AtanRatio = N3.frac (2459913619230000000000) (26477484378459381166181) := by simp only [q11EdgeS005G032082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (26477484378459381166181 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (26477484378459381166181 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2459913619230000000000 : Int) * 26477484378459381166181 = (2459913619230000000000 : Int) * 26477484378459381166181 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082F04AtanReduced - ((q11EdgeS005G032082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082F04AtanReduced * ((q11EdgeS005G032082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082F04AtanDown_exact : rdn q11EdgeS005G032082F04AtanRatio = q11EdgeS005G032082F04AtanDown := by
  have hBridge1 : q11EdgeS005G032082F04AtanRatio = N3.frac (2459913619230000000000) (26477484378459381166181) := by simp only [q11EdgeS005G032082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (26477484378459381166181 : Nat) := by decide +kernel
  have hInt3 : (102151080102 : Int) * 26477484378459381166181 ≤ (2459913619230000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2459913619230000000000 : Int) * 1099511627776 < ((102151080102 : Int)+1) * 26477484378459381166181 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082F04AtanRatio) = N3.frac (102151080102) 1099511627776 := root129_rdn_cert (102151080102 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (102151080102 : Int) * 549755813888 = (51075540051 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082F04AtanRatio) = q11EdgeS005G032082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082F04AtanUp_exact : rup q11EdgeS005G032082F04AtanRatio = q11EdgeS005G032082F04AtanUp := by
  have hBridge1 : q11EdgeS005G032082F04AtanRatio = N3.frac (2459913619230000000000) (26477484378459381166181) := by simp only [q11EdgeS005G032082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (26477484378459381166181 : Nat) := by decide +kernel
  have hInt3 : ((102151080103 : Int)-1) * 26477484378459381166181 < (2459913619230000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2459913619230000000000 : Int) * 1099511627776 ≤ (102151080103 : Int) * 26477484378459381166181 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082F04AtanRatio) = N3.frac (102151080103) 1099511627776 := root129_rup_cert (102151080103 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082F04AtanUp = N3.frac (102151080103) (1099511627776) := by simp only [q11EdgeS005G032082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (102151080103 : Int) * 1099511627776 = (102151080103 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082F04AtanRatio) = q11EdgeS005G032082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082F04AtanH0 : Rat := ((968086468871542539872430830551819275885006392672819490783396685426505662833902218445990057230297871734200722130062779333 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G032082F04AtanH1 : Rat := ((3195789832285099045509730876705444241472854773854230624923849561277799227578649711992386540906121 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G032082F04AtanH2 : Rat := ((2112719305540780726355686288058834128519626747306020410203797761420829813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G032082F04AtanH3 : Rat := ((998084518462146075767606259153751592250705406071 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G032082F04AtanH4 : Rat := ((3301067606816718484698575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G032082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082F04AtanP1 : Rat := ((2608710791501305082601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G032082F04AtanP2 : Rat := ((6805371993695365638380056880623595432925201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G032082F04AtanP3 : Rat := ((17753247360133851876962645466255583725462378449436165242359527801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G032082F04AtanP4 : Rat := ((46313087972573235730135943341325225503070421683240361068914949594830928859419660890401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G032082F04AtanP5 : Rat := ((120817452381801098478590604851697355632050310785611183288251434332245995396201861636850684836776882513013001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G032082F04AtanP6 : Rat := ((315177791830099580562654177209802244898736965421505834985708915704344243537391422866285744758971332698640066922787045923691895601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G032082F04AtanH6_exact : hsum (-q11EdgeS005G032082F04AtanDown ^ 2) 6 0 = q11EdgeS005G032082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge8 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (-2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082F04AtanH5_exact : hsum (-q11EdgeS005G032082F04AtanDown ^ 2) 5 1 = q11EdgeS005G032082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge8 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (-2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2608710791501305082601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH6)) = q11EdgeS005G032082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F04AtanDown ^ 2) 5 0 q11EdgeS005G032082F04AtanH6 q11EdgeS005G032082F04AtanH5 q11EdgeS005G032082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_800e69a9c3e08b54 : q11EdgeS005G032082F04AtanH4 = N3.frac (3301067606816718484698575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanH4_exact : hsum (-q11EdgeS005G032082F04AtanDown ^ 2) 4 2 = q11EdgeS005G032082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge8 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (-2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F04AtanH4 = N3.frac (3301067606816718484698575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_800e69a9c3e08b54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2608710791501305082601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2608710791501305082601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH5) = N3.frac (-2608710791501305082601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2608710791501305082601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3301067606816718484698575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH5)) = N3.frac (3301067606816718484698575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3301067606816718484698575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3301067606816718484698575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH5)) = q11EdgeS005G032082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F04AtanDown ^ 2) 4 1 q11EdgeS005G032082F04AtanH5 q11EdgeS005G032082F04AtanH4 q11EdgeS005G032082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7475d82af6fd4051 : q11EdgeS005G032082F04AtanH3 = N3.frac (998084518462146075767606259153751592250705406071) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanH3_exact : hsum (-q11EdgeS005G032082F04AtanDown ^ 2) 3 3 = q11EdgeS005G032082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge8 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (-2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F04AtanH3 = N3.frac (998084518462146075767606259153751592250705406071) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7475d82af6fd4051
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F04AtanH4 = N3.frac (3301067606816718484698575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_800e69a9c3e08b54
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2608710791501305082601 : Int) * (3301067606816718484698575 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-956836743264240071061009048384711966106888175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH4) = N3.frac (-956836743264240071061009048384711966106888175) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-956836743264240071061009048384711966106888175 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998084518462146075767606259153751592250705406071 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH4)) = N3.frac (998084518462146075767606259153751592250705406071) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998084518462146075767606259153751592250705406071 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998084518462146075767606259153751592250705406071 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH4)) = q11EdgeS005G032082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F04AtanDown ^ 2) 3 2 q11EdgeS005G032082F04AtanH4 q11EdgeS005G032082F04AtanH3 q11EdgeS005G032082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_277f54a3cc7714e5 : q11EdgeS005G032082F04AtanH2 = N3.frac (2112719305540780726355686288058834128519626747306020410203797761420829813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanH2_exact : hsum (-q11EdgeS005G032082F04AtanDown ^ 2) 2 4 = q11EdgeS005G032082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge8 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (-2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F04AtanH2 = N3.frac (2112719305540780726355686288058834128519626747306020410203797761420829813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_277f54a3cc7714e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F04AtanH3 = N3.frac (998084518462146075767606259153751592250705406071) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7475d82af6fd4051
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2608710791501305082601 : Int) * (998084518462146075767606259153751592250705406071 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2603713854142584034843703504497942167062963224491729757251939901870671 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH3) = N3.frac (-2603713854142584034843703504497942167062963224491729757251939901870671) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2603713854142584034843703504497942167062963224491729757251939901870671 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2112719305540780726355686288058834128519626747306020410203797761420829813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH3)) = N3.frac (2112719305540780726355686288058834128519626747306020410203797761420829813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2112719305540780726355686288058834128519626747306020410203797761420829813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2112719305540780726355686288058834128519626747306020410203797761420829813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH3)) = q11EdgeS005G032082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F04AtanDown ^ 2) 2 3 q11EdgeS005G032082F04AtanH3 q11EdgeS005G032082F04AtanH2 q11EdgeS005G032082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7b07d9824f1b3ed1 : q11EdgeS005G032082F04AtanH1 = N3.frac (3195789832285099045509730876705444241472854773854230624923849561277799227578649711992386540906121) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanH1_exact : hsum (-q11EdgeS005G032082F04AtanDown ^ 2) 1 5 = q11EdgeS005G032082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge8 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (-2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F04AtanH1 = N3.frac (3195789832285099045509730876705444241472854773854230624923849561277799227578649711992386540906121) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7b07d9824f1b3ed1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F04AtanH2 = N3.frac (2112719305540780726355686288058834128519626747306020410203797761420829813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_277f54a3cc7714e5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2608710791501305082601 : Int) * (2112719305540780726355686288058834128519626747306020410203797761420829813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5511473651777377697385745362869581126289608073734734959772827245361968965380580063527928383613 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH2) = N3.frac (-5511473651777377697385745362869581126289608073734734959772827245361968965380580063527928383613) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5511473651777377697385745362869581126289608073734734959772827245361968965380580063527928383613 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3195789832285099045509730876705444241472854773854230624923849561277799227578649711992386540906121 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH2)) = N3.frac (3195789832285099045509730876705444241472854773854230624923849561277799227578649711992386540906121) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3195789832285099045509730876705444241472854773854230624923849561277799227578649711992386540906121 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3195789832285099045509730876705444241472854773854230624923849561277799227578649711992386540906121 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH2)) = q11EdgeS005G032082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F04AtanDown ^ 2) 1 4 q11EdgeS005G032082F04AtanH2 q11EdgeS005G032082F04AtanH1 q11EdgeS005G032082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5675e41dcf57875a : q11EdgeS005G032082F04AtanH0 = N3.frac (968086468871542539872430830551819275885006392672819490783396685426505662833902218445990057230297871734200722130062779333) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanH0_exact : hsum (-q11EdgeS005G032082F04AtanDown ^ 2) 0 6 = q11EdgeS005G032082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge8 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (-2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F04AtanH0 = N3.frac (968086468871542539872430830551819275885006392672819490783396685426505662833902218445990057230297871734200722130062779333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5675e41dcf57875a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F04AtanH1 = N3.frac (3195789832285099045509730876705444241472854773854230624923849561277799227578649711992386540906121) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7b07d9824f1b3ed1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2608710791501305082601 : Int) * (3195789832285099045509730876705444241472854773854230624923849561277799227578649711992386540906121 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2778963807617427918124717515719368272158382951449115114849264054108921615789051019257463290066449655274591551097166907 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH1) = N3.frac (-2778963807617427918124717515719368272158382951449115114849264054108921615789051019257463290066449655274591551097166907) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2778963807617427918124717515719368272158382951449115114849264054108921615789051019257463290066449655274591551097166907 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968086468871542539872430830551819275885006392672819490783396685426505662833902218445990057230297871734200722130062779333 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH1)) = N3.frac (968086468871542539872430830551819275885006392672819490783396685426505662833902218445990057230297871734200722130062779333) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968086468871542539872430830551819275885006392672819490783396685426505662833902218445990057230297871734200722130062779333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968086468871542539872430830551819275885006392672819490783396685426505662833902218445990057230297871734200722130062779333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082F04AtanDown ^ 2)) * q11EdgeS005G032082F04AtanH1)) = q11EdgeS005G032082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F04AtanDown ^ 2) 0 5 q11EdgeS005G032082F04AtanH1 q11EdgeS005G032082F04AtanH0 q11EdgeS005G032082F04AtanH1_exact hBridge33
theorem q11EdgeS005G032082F04AtanP0_exact : (q11EdgeS005G032082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G032082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4f19b8bd90e78cfa : q11EdgeS005G032082F04AtanP1 = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanP1_exact : (q11EdgeS005G032082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G032082F04AtanP1 = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f19b8bd90e78cfa
  have hBridge2 : q11EdgeS005G032082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge10 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2608710791501305082601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F04AtanP0 * (q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2608710791501305082601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2608710791501305082601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F04AtanP0 * (q11EdgeS005G032082F04AtanDown ^ 2)) = q11EdgeS005G032082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F04AtanDown ^ 2) 0 q11EdgeS005G032082F04AtanP0 q11EdgeS005G032082F04AtanP1 q11EdgeS005G032082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_594b04cc6b3e3a4f : q11EdgeS005G032082F04AtanP2 = N3.frac (6805371993695365638380056880623595432925201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanP2_exact : (q11EdgeS005G032082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G032082F04AtanP2 = N3.frac (6805371993695365638380056880623595432925201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_594b04cc6b3e3a4f
  have hBridge2 : q11EdgeS005G032082F04AtanP1 = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f19b8bd90e78cfa
  have hBridge3 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge10 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2608710791501305082601 : Int) * (2608710791501305082601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6805371993695365638380056880623595432925201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F04AtanP1 * (q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (6805371993695365638380056880623595432925201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6805371993695365638380056880623595432925201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6805371993695365638380056880623595432925201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F04AtanP1 * (q11EdgeS005G032082F04AtanDown ^ 2)) = q11EdgeS005G032082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F04AtanDown ^ 2) 1 q11EdgeS005G032082F04AtanP1 q11EdgeS005G032082F04AtanP2 q11EdgeS005G032082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3213949914a09a70 : q11EdgeS005G032082F04AtanP3 = N3.frac (17753247360133851876962645466255583725462378449436165242359527801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanP3_exact : (q11EdgeS005G032082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G032082F04AtanP3 = N3.frac (17753247360133851876962645466255583725462378449436165242359527801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3213949914a09a70
  have hBridge2 : q11EdgeS005G032082F04AtanP2 = N3.frac (6805371993695365638380056880623595432925201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_594b04cc6b3e3a4f
  have hBridge3 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge10 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6805371993695365638380056880623595432925201 : Int) * (2608710791501305082601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (17753247360133851876962645466255583725462378449436165242359527801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F04AtanP2 * (q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (17753247360133851876962645466255583725462378449436165242359527801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17753247360133851876962645466255583725462378449436165242359527801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (17753247360133851876962645466255583725462378449436165242359527801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F04AtanP2 * (q11EdgeS005G032082F04AtanDown ^ 2)) = q11EdgeS005G032082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F04AtanDown ^ 2) 2 q11EdgeS005G032082F04AtanP2 q11EdgeS005G032082F04AtanP3 q11EdgeS005G032082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4678ffabed6d185e : q11EdgeS005G032082F04AtanP4 = N3.frac (46313087972573235730135943341325225503070421683240361068914949594830928859419660890401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanP4_exact : (q11EdgeS005G032082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G032082F04AtanP4 = N3.frac (46313087972573235730135943341325225503070421683240361068914949594830928859419660890401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4678ffabed6d185e
  have hBridge2 : q11EdgeS005G032082F04AtanP3 = N3.frac (17753247360133851876962645466255583725462378449436165242359527801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3213949914a09a70
  have hBridge3 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge10 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17753247360133851876962645466255583725462378449436165242359527801 : Int) * (2608710791501305082601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (46313087972573235730135943341325225503070421683240361068914949594830928859419660890401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F04AtanP3 * (q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (46313087972573235730135943341325225503070421683240361068914949594830928859419660890401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46313087972573235730135943341325225503070421683240361068914949594830928859419660890401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (46313087972573235730135943341325225503070421683240361068914949594830928859419660890401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F04AtanP3 * (q11EdgeS005G032082F04AtanDown ^ 2)) = q11EdgeS005G032082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F04AtanDown ^ 2) 3 q11EdgeS005G032082F04AtanP3 q11EdgeS005G032082F04AtanP4 q11EdgeS005G032082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_100028b41963355e : q11EdgeS005G032082F04AtanP5 = N3.frac (120817452381801098478590604851697355632050310785611183288251434332245995396201861636850684836776882513013001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanP5_exact : (q11EdgeS005G032082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G032082F04AtanP5 = N3.frac (120817452381801098478590604851697355632050310785611183288251434332245995396201861636850684836776882513013001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_100028b41963355e
  have hBridge2 : q11EdgeS005G032082F04AtanP4 = N3.frac (46313087972573235730135943341325225503070421683240361068914949594830928859419660890401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4678ffabed6d185e
  have hBridge3 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge10 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46313087972573235730135943341325225503070421683240361068914949594830928859419660890401 : Int) * (2608710791501305082601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (120817452381801098478590604851697355632050310785611183288251434332245995396201861636850684836776882513013001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F04AtanP4 * (q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (120817452381801098478590604851697355632050310785611183288251434332245995396201861636850684836776882513013001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120817452381801098478590604851697355632050310785611183288251434332245995396201861636850684836776882513013001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (120817452381801098478590604851697355632050310785611183288251434332245995396201861636850684836776882513013001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F04AtanP4 * (q11EdgeS005G032082F04AtanDown ^ 2)) = q11EdgeS005G032082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F04AtanDown ^ 2) 4 q11EdgeS005G032082F04AtanP4 q11EdgeS005G032082F04AtanP5 q11EdgeS005G032082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e0a348db77315bc2 : q11EdgeS005G032082F04AtanP6 = N3.frac (315177791830099580562654177209802244898736965421505834985708915704344243537391422866285744758971332698640066922787045923691895601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanP6_exact : (q11EdgeS005G032082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G032082F04AtanP6 = N3.frac (315177791830099580562654177209802244898736965421505834985708915704344243537391422866285744758971332698640066922787045923691895601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e0a348db77315bc2
  have hBridge2 : q11EdgeS005G032082F04AtanP5 = N3.frac (120817452381801098478590604851697355632050310785611183288251434332245995396201861636850684836776882513013001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_100028b41963355e
  have hBridge3 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51075540051 : Int) * (51075540051 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2608710791501305082601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F04AtanDown ^ 2) = (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanDown) := pow_two q11EdgeS005G032082F04AtanDown
  have hBridge10 : (q11EdgeS005G032082F04AtanDown ^ 2) = N3.frac (2608710791501305082601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120817452381801098478590604851697355632050310785611183288251434332245995396201861636850684836776882513013001 : Int) * (2608710791501305082601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (315177791830099580562654177209802244898736965421505834985708915704344243537391422866285744758971332698640066922787045923691895601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F04AtanP5 * (q11EdgeS005G032082F04AtanDown ^ 2)) = N3.frac (315177791830099580562654177209802244898736965421505834985708915704344243537391422866285744758971332698640066922787045923691895601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (315177791830099580562654177209802244898736965421505834985708915704344243537391422866285744758971332698640066922787045923691895601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (315177791830099580562654177209802244898736965421505834985708915704344243537391422866285744758971332698640066922787045923691895601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F04AtanP5 * (q11EdgeS005G032082F04AtanDown ^ 2)) = q11EdgeS005G032082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F04AtanDown ^ 2) 5 q11EdgeS005G032082F04AtanP5 q11EdgeS005G032082F04AtanP6 q11EdgeS005G032082F04AtanP5_exact hBridge19
def q11EdgeS005G032082F04AtanSeries : QI := ⟨((194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141 : Rat) / (5005 * 2 ^ 507)), ((194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G032082F04AtanShifted : QI := ⟨((194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141 : Rat) / (5005 * 2 ^ 507)), ((194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G032082F04AtanPositive : QI := ⟨((59123801620423646190215037011756145280691427625334634126901396337992906442449412286762329278670739423389055011493033184781096141775702841891061501319019728861195664420969 : Rat) / (95462799072265625 * 2 ^ 507)), ((59123801620460260891380697241853377130203092872062240516677491351990584952087015312658073169842032387764153784614099258930255157939666244959754079348314620238233131224983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G032082F04AtanValue : QI := ⟨((812625069485 : Rat) / 549755813888), ((406312534743 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_bbbb954ed3b7a0fd : q11EdgeS005G032082F04AtanSeries.lo = N3.frac (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e6c80d944a232e0 : q11EdgeS005G032082F04AtanSeries.hi = N3.frac (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanSeries_exact : atser q11EdgeS005G032082F04AtanRatio = q11EdgeS005G032082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082F04AtanRatio q11EdgeS005G032082F04AtanDown q11EdgeS005G032082F04AtanUp q11EdgeS005G032082F04AtanH0 q11EdgeS005G032082F04AtanP6 q11EdgeS005G032082F04AtanSeries
    q11EdgeS005G032082F04AtanDown_exact q11EdgeS005G032082F04AtanUp_exact q11EdgeS005G032082F04AtanH0_exact q11EdgeS005G032082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F04AtanDown = N3.frac (51075540051) (549755813888) := by simp only [q11EdgeS005G032082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082F04AtanUp = N3.frac (102151080103) (1099511627776) := by simp only [q11EdgeS005G032082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082F04AtanH0 = N3.frac (968086468871542539872430830551819275885006392672819490783396685426505662833902218445990057230297871734200722130062779333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5675e41dcf57875a
  have hBridge7 : q11EdgeS005G032082F04AtanP6 = N3.frac (315177791830099580562654177209802244898736965421505834985708915704344243537391422866285744758971332698640066922787045923691895601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e0a348db77315bc2
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (51075540051 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G032082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (51075540051 : Int) * (968086468871542539872430830551819275885006392672819490783396685426505662833902218445990057230297871734200722130062779333 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (49445539213679635769404605316576639856378462479351624840600802772322137999051274918855916148413861078420229809627143516967016565983 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanH0) = N3.frac (49445539213679635769404605316576639856378462479351624840600802772322137999051274918855916148413861078420229809627143516967016565983) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51075540051 : Int) * (315177791830099580562654177209802244898736965421505834985708915704344243537391422866285744758971332698640066922787045923691895601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (16097875929803991714346144542941705989115150316700323371542772736685017285485333534670854774047203644810236651348130088619501703552986215651 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanP6) = N3.frac (16097875929803991714346144542941705989115150316700323371542772736685017285485333534670854774047203644810236651348130088619501703552986215651) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (16097875929803991714346144542941705989115150316700323371542772736685017285485333534670854774047203644810236651348130088619501703552986215651 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (16097875929803991714346144542941705989115150316700323371542772736685017285485333534670854774047203644810236651348130088619501703552986215651 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanP6) / (13 : Rat)) = N3.frac (16097875929803991714346144542941705989115150316700323371542772736685017285485333534670854774047203644810236651348130088619501703552986215651) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((49445539213679635769404605316576639856378462479351624840600802772322137999051274918855916148413861078420229809627143516967016565983 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (16097875929803991714346144542941705989115150316700323371542772736685017285485333534670854774047203644810236651348130088619501703552986215651 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanH0) - ((q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanP6) / (13 : Rat))) = N3.frac (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((49445539213679635769404605316576639856378462479351624840600802772322137999051274918855916148413861078420229809627143516967016565983 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (16097875929803991714346144542941705989115150316700323371542772736685017285485333534670854774047203644810236651348130088619501703552986215651 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (194271964315607254749086512500451743159740621205586988013383501582409470216746875209198396549324070207762878639019370723481740638673695158810597854953261411 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanH0) + ((q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanP6) / (13 : Rat))) = N3.frac (194271964315607254749086512500451743159740621205586988013383501582409470216746875209198396549324070207762878639019370723481740638673695158810597854953261411) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((102151080103 : Int) * 549755813888 - (51075540051 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082F04AtanUp - q11EdgeS005G032082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((194271964315607254749086512500451743159740621205586988013383501582409470216746875209198396549324070207762878639019370723481740638673695158810597854953261411 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanH0) + ((q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G032082F04AtanUp - q11EdgeS005G032082F04AtanDown)) = N3.frac (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G032082F04AtanSeries.lo = N3.frac (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbbb954ed3b7a0fd
  have hBridge52 : q11EdgeS005G032082F04AtanSeries.hi = N3.frac (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e6c80d944a232e0
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanH0) - ((q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanP6) / (13 : Rat))) = q11EdgeS005G032082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanH0) + ((q11EdgeS005G032082F04AtanDown * q11EdgeS005G032082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G032082F04AtanUp - q11EdgeS005G032082F04AtanDown)) = q11EdgeS005G032082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dcf8ace439129dfd : q11EdgeS005G032082F04AtanShifted.lo = N3.frac (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd26b3a226f2376e : q11EdgeS005G032082F04AtanShifted.hi = N3.frac (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanShifted_exact : atanS q11EdgeS005G032082F04AtanReduced = q11EdgeS005G032082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082F04AtanReduced q11EdgeS005G032082F04AtanRatio q11EdgeS005G032082F04AtanIndex q11EdgeS005G032082F04AtanSeries q11EdgeS005G032082F04AtanShifted
    q11EdgeS005G032082F04AtanIndex_exact q11EdgeS005G032082F04AtanRatio_exact q11EdgeS005G032082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F04AtanSeries.lo = N3.frac (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbbb954ed3b7a0fd
  have hBridge5 : q11EdgeS005G032082F04AtanSeries.hi = N3.frac (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e6c80d944a232e0
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G032082F04AtanSeries.lo) = N3.frac (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G032082F04AtanSeries.hi) = N3.frac (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G032082F04AtanShifted.lo = N3.frac (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dcf8ace439129dfd
  have hBridge17 : q11EdgeS005G032082F04AtanShifted.hi = N3.frac (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fd26b3a226f2376e
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G032082F04AtanSeries.lo) = q11EdgeS005G032082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G032082F04AtanSeries.hi) = q11EdgeS005G032082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G032082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7bef037e1a8edf67 : q11EdgeS005G032082F04AtanPositive.lo = N3.frac (59123801620423646190215037011756145280691427625334634126901396337992906442449412286762329278670739423389055011493033184781096141775702841891061501319019728861195664420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b53de1bdfcbd7417 : q11EdgeS005G032082F04AtanPositive.hi = N3.frac (59123801620460260891380697241853377130203092872062240516677491351990584952087015312658073169842032387764153784614099258930255157939666244959754079348314620238233131224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F04AtanPositive_exact : atanP q11EdgeS005G032082F04AtanMagnitude = q11EdgeS005G032082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082F04AtanMagnitude q11EdgeS005G032082F04AtanReduced q11EdgeS005G032082F04AtanShifted q11EdgeS005G032082F04AtanPositive
    q11EdgeS005G032082F04AtanReduced_exact q11EdgeS005G032082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F04AtanMagnitude = N3.frac (26477484378459381166181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 2459913619230000000000 < (26477484378459381166181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082F04AtanShifted.lo = N3.frac (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dcf8ace439129dfd
  have hBridge24 : q11EdgeS005G032082F04AtanShifted.hi = N3.frac (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fd26b3a226f2376e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (194271964317514524218609405703340524182093501742729533631552224801409724194154710359685814387300404686013950088684279633425910578565262189850006774381726051 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59123801620423646190215037011756145280691427625334634126901396337992906442449412286762329278670739423389055011493033184781096141775702841891061501319019728861195664420969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082F04AtanShifted.hi) = N3.frac (59123801620423646190215037011756145280691427625334634126901396337992906442449412286762329278670739423389055011493033184781096141775702841891061501319019728861195664420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (194271964315594859384620563426831696628442556091975369347639642333413382281739627745888572842502373649586862292212866841260202578505458142498862055567210141 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59123801620460260891380697241853377130203092872062240516677491351990584952087015312658073169842032387764153784614099258930255157939666244959754079348314620238233131224983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082F04AtanShifted.lo) = N3.frac (59123801620460260891380697241853377130203092872062240516677491351990584952087015312658073169842032387764153784614099258930255157939666244959754079348314620238233131224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082F04AtanPositive.lo = N3.frac (59123801620423646190215037011756145280691427625334634126901396337992906442449412286762329278670739423389055011493033184781096141775702841891061501319019728861195664420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7bef037e1a8edf67
  have hBridge46 : q11EdgeS005G032082F04AtanPositive.hi = N3.frac (59123801620460260891380697241853377130203092872062240516677491351990584952087015312658073169842032387764153784614099258930255157939666244959754079348314620238233131224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b53de1bdfcbd7417
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59123801620423646190215037011756145280691427625334634126901396337992906442449412286762329278670739423389055011493033184781096141775702841891061501319019728861195664420969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59123801620423646190215037011756145280691427625334634126901396337992906442449412286762329278670739423389055011493033184781096141775702841891061501319019728861195664420969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082F04AtanShifted.hi) = q11EdgeS005G032082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59123801620460260891380697241853377130203092872062240516677491351990584952087015312658073169842032387764153784614099258930255157939666244959754079348314620238233131224983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59123801620460260891380697241853377130203092872062240516677491351990584952087015312658073169842032387764153784614099258930255157939666244959754079348314620238233131224983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082F04AtanShifted.lo) = q11EdgeS005G032082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082F04AtanValue_exact : atanI q11EdgeS005G032082F04AtanArgument = q11EdgeS005G032082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082F04AtanArgument q11EdgeS005G032082F04AtanMagnitude q11EdgeS005G032082F04AtanPositive q11EdgeS005G032082F04AtanValue
    q11EdgeS005G032082F04AtanMagnitude_exact q11EdgeS005G032082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F04AtanArgument = N3.frac (26477484378459381166181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2459913619230000000000 ≤ (26477484378459381166181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G032082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082F04AtanPositive.lo = N3.frac (59123801620423646190215037011756145280691427625334634126901396337992906442449412286762329278670739423389055011493033184781096141775702841891061501319019728861195664420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7bef037e1a8edf67
  have hBridge10 : q11EdgeS005G032082F04AtanPositive.hi = N3.frac (59123801620460260891380697241853377130203092872062240516677491351990584952087015312658073169842032387764153784614099258930255157939666244959754079348314620238233131224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b53de1bdfcbd7417
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1625250138970 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59123801620423646190215037011756145280691427625334634126901396337992906442449412286762329278670739423389055011493033184781096141775702841891061501319019728861195664420969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32440923687986039599510487230509650906709955703931552724065705648246855936722965612538562329969092301423189440547142396759387598611202317978975821215411749133473697234944 rfl
  have hInt13 : (59123801620423646190215037011756145280691427625334634126901396337992906442449412286762329278670739423389055011493033184781096141775702841891061501319019728861195664420969 : Int) * 1099511627776 < ((1625250138970 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7557416137502705662735641755384230335585682578406189637662500644041107078426927324938895707362817626653441062525216381075408224172382623993458945837388250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS005G032082F04AtanPositive.lo) = N3.frac (1625250138970) 1099511627776 := root129_rdn_cert (1625250138970 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1625250138972 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59123801620460260891380697241853377130203092872062240516677491351990584952087015312658073169842032387764153784614099258930255157939666244959754079348314620238233131224983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32700873541684178565218455852857895794293476320526763375762502572733499783105518927217626795278413048470434041666527702830688395578187389126461285650183023354471207927807 rfl
  have hInt17 : (59123801620460260891380697241853377130203092872062240516677491351990584952087015312658073169842032387764153784614099258930255157939666244959754079348314620238233131224983 : Int) * 1099511627776 ≤ (1625250138972 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7297466283804566697027673133035985448002161961810978985965703719554463232044374010259831242053496879606196461405831075004107427205397552845973481402616976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS005G032082F04AtanPositive.hi) = N3.frac (1625250138972) 1099511627776 := root129_rup_cert (1625250138972 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G032082F04AtanValue.lo = N3.frac (812625069485) (549755813888) := by simp only [q11EdgeS005G032082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G032082F04AtanValue.hi = N3.frac (406312534743) (274877906944) := by simp only [q11EdgeS005G032082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1625250138970 : Int) * 549755813888 = (812625069485 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G032082F04AtanPositive.lo) = q11EdgeS005G032082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1625250138972 : Int) * 274877906944 = (406312534743 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G032082F04AtanPositive.hi) = q11EdgeS005G032082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G032082F04 : EV := ⟨⟨((3078535557391 : Rat) / 1099511627776), ((3078535557399 : Rat) / 1099511627776)⟩, ⟨((3285181321429 : Rat) / 2199023255552), ((410647665179 : Rat) / 274877906944)⟩, ⟨((812625069485 : Rat) / 549755813888), ((406312534743 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G032082F04AtU_exact : edge q11EdgeS005G032082F04U q11EdgeS005G032082Y = q11EdgeS005G032082F04 := by
  refine q11Edge082_exact q11EdgeS005G032082F04U q11EdgeS005G032082Y q11EdgeS005G032082F04LogArgument q11EdgeS005G032082F04AtanArgument q11EdgeS005G032082F04LogValue q11EdgeS005G032082F04AtanValue q11EdgeS005G032082F04
    q11EdgeS005G032082F04LogArgument_exact q11EdgeS005G032082F04AtanArgument_exact q11EdgeS005G032082F04LogValue_exact q11EdgeS005G032082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F04U = N3.frac (26477484378459381166181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (5969507650572297845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 5969507650572297845000 ≤ (26477484378459381166181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G032082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082F04LogValue.lo = N3.frac (3285181321429) (1099511627776) := by simp only [q11EdgeS005G032082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082F04LogValue.hi = N3.frac (410647665179) (137438953472) := by simp only [q11EdgeS005G032082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3285181321429 : Int) * (2199023255552 : Int) = (3285181321429 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.lo) = N3.frac (3285181321429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (410647665179 : Int) * (274877906944 : Int) = (410647665179 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.hi) = N3.frac (410647665179) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082F04AtanValue.lo = N3.frac (812625069485) (549755813888) := by simp only [q11EdgeS005G032082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082F04AtanValue.hi = N3.frac (406312534743) (274877906944) := by simp only [q11EdgeS005G032082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3285181321429 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1086158065877 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.lo) - (1 : Rat)) = N3.frac (1086158065877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (26477484378459381166181 : Int) * (1086158065877 : Int) * (13127086147804065243057293885440000 : Int) = (28758733221795922928465475682505737 : Int) * 5969507650572297845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.lo) - (1 : Rat))) = N3.frac (28758733221795922928465475682505737) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (812625069485 : Int) * (22392000115659227011219456 : Int) = (13639379610766079299921875 : Int) * 5213543799626461 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082F04AtanValue.lo) = N3.frac (13639379610766079299921875) (22392000115659227011219456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((28758733221795922928465475682505737 : Int) * 22392000115659227011219456 + (13639379610766079299921875 : Int) * 13127086147804065243057293885440000) * (13127086147804065243057293885440000 : Int) = (36754683124811429257251675682505737 : Int) * 13127086147804065243057293885440000 * 22392000115659227011219456 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F04AtanValue.lo)) = N3.frac (36754683124811429257251675682505737) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((410647665179 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (135769758235 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.hi) - (1 : Rat)) = N3.frac (135769758235) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (328177153695101631076432347136000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (26477484378459381166181 : Int) * (135769758235 : Int) * (328177153695101631076432347136000 : Int) = (718968330546883884540021345650107 : Int) * 5969507650572297845000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.hi) - (1 : Rat))) = N3.frac (718968330546883884540021345650107) (328177153695101631076432347136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11196000057829613505609728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (406312534743 : Int) * (11196000057829613505609728 : Int) = (6819689805391431822515625 : Int) * 5213543799626461 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082F04AtanValue.hi) = N3.frac (6819689805391431822515625) (11196000057829613505609728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (328177153695101631076432347136000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11196000057829613505609728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (328177153695101631076432347136000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((718968330546883884540021345650107 : Int) * 11196000057829613505609728 + (6819689805391431822515625 : Int) * 328177153695101631076432347136000) * (328177153695101631076432347136000 : Int) = (918867078122517534121599345650107 : Int) * 328177153695101631076432347136000 * 11196000057829613505609728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F04AtanValue.hi)) = N3.frac (918867078122517534121599345650107) (328177153695101631076432347136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13127086147804065243057293885440000 : Nat) := by decide +kernel
  have hInt79 : (3078535557391 : Int) * 13127086147804065243057293885440000 ≤ (36754683124811429257251675682505737 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (36754683124811429257251675682505737 : Int) * 1099511627776 < ((3078535557391 : Int)+1) * 13127086147804065243057293885440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F04AtanValue.lo))) = N3.frac (3078535557391) 1099511627776 := root129_rdn_cert (3078535557391 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (328177153695101631076432347136000 : Nat) := by decide +kernel
  have hInt83 : ((3078535557399 : Int)-1) * 328177153695101631076432347136000 < (918867078122517534121599345650107 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (918867078122517534121599345650107 : Int) * 1099511627776 ≤ (3078535557399 : Int) * 328177153695101631076432347136000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F04AtanValue.hi))) = N3.frac (3078535557399) 1099511627776 := root129_rup_cert (3078535557399 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082F04.g.lo = N3.frac (3078535557391) (1099511627776) := by simp only [q11EdgeS005G032082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3078535557391 : Int) * 1099511627776 = (3078535557391 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F04AtanValue.lo))) = q11EdgeS005G032082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082F04.g.hi = N3.frac (3078535557399) (1099511627776) := by simp only [q11EdgeS005G032082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3078535557399 : Int) * 1099511627776 = (3078535557399 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F04AtanValue.hi))) = q11EdgeS005G032082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082F04.l.lo = N3.frac (3285181321429) (2199023255552) := by simp only [q11EdgeS005G032082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3285181321429 : Int) * 2199023255552 = (3285181321429 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.lo) = q11EdgeS005G032082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082F04.l.hi = N3.frac (410647665179) (274877906944) := by simp only [q11EdgeS005G032082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (410647665179 : Int) * 274877906944 = (410647665179 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F04LogValue.hi) = q11EdgeS005G032082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082F04.a.lo = N3.frac (812625069485) (549755813888) := by simp only [q11EdgeS005G032082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (812625069485 : Int) * 549755813888 = (812625069485 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082F04AtanValue.lo = q11EdgeS005G032082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082F04.a.hi = N3.frac (406312534743) (274877906944) := by simp only [q11EdgeS005G032082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (406312534743 : Int) * 274877906944 = (406312534743 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082F04AtanValue.hi = q11EdgeS005G032082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082F04_exact : edge (q11EdgeS005G032082X + frequencyEdge 4) q11EdgeS005G032082Y = q11EdgeS005G032082F04 := by
  rw [q11EdgeS005G032082F04U_exact]
  exact q11EdgeS005G032082F04AtU_exact

end Li2Lean.P0.Q11Data
end
