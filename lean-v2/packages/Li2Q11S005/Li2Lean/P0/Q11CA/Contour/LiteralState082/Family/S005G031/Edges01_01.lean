/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G031.Coordinates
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

def q11EdgeS005G031082P01U : Rat := ((-94601722653174584257 : Rat) / 227662832308024722500)
def q11EdgeS005G031082P01LogArgument : Rat := ((20108418984065474356625028783554792242049 : Rat) / 51830365214511785395607469671202006250000)
def q11EdgeS005G031082P01AtanArgument : Rat := ((-94601722653174584257 : Rat) / 105635851182812500000)
theorem q11EdgeS005G031082P01U_exact : q11EdgeS005G031082X - pinnedEdge 1 = q11EdgeS005G031082P01U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 32 - (12 : Int) * 455325664616049445000) * (227662832308024722500 : Int) = (-94601722653174584257 : Int) * 455325664616049445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X - pinnedEdge 1) = N3.frac (-94601722653174584257) (227662832308024722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082P01U = N3.frac (-94601722653174584257) (227662832308024722500) := by simp only [q11EdgeS005G031082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-94601722653174584257 : Int) * 227662832308024722500 = (-94601722653174584257 : Int) * 227662832308024722500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X - pinnedEdge 1) = q11EdgeS005G031082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082P01LogArgument_exact : q11EdgeS005G031082P01U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082P01LogArgument := by
  have hBridge1 : q11EdgeS005G031082P01U = N3.frac (-94601722653174584257) (227662832308024722500) := by simp only [q11EdgeS005G031082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94601722653174584257 : Int) * (-94601722653174584257 : Int) * (51830365214511785395607469671202006250000 : Int) = (8949485928948165301329618627304792242049 : Int) * 227662832308024722500 * 227662832308024722500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P01U * q11EdgeS005G031082P01U) = N3.frac (8949485928948165301329618627304792242049) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01U ^ 2) = (q11EdgeS005G031082P01U * q11EdgeS005G031082P01U) := pow_two q11EdgeS005G031082P01U
  have hBridge8 : (q11EdgeS005G031082P01U ^ 2) = N3.frac (8949485928948165301329618627304792242049) (51830365214511785395607469671202006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42254340473125000 : Int) * (42254340473125000 : Int) * (8292858434321885663297195147392321 : Int) = (1785429288818769448847265625000000 : Int) * 91065132923209889 * 91065132923209889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G031082Y * q11EdgeS005G031082Y) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G031082Y ^ 2) = (q11EdgeS005G031082Y * q11EdgeS005G031082Y) := pow_two q11EdgeS005G031082Y
  have hBridge16 : (q11EdgeS005G031082Y ^ 2) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := hBridge15.trans hBridge14
  have hInt17 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((8949485928948165301329618627304792242049 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 51830365214511785395607469671202006250000) * (51830365214511785395607469671202006250000 : Int) = (20108418984065474356625028783554792242049 : Int) * 51830365214511785395607469671202006250000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082P01U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (20108418984065474356625028783554792242049) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082P01LogArgument = N3.frac (20108418984065474356625028783554792242049) (51830365214511785395607469671202006250000) := by simp only [q11EdgeS005G031082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20108418984065474356625028783554792242049 : Int) * 51830365214511785395607469671202006250000 = (20108418984065474356625028783554792242049 : Int) * 51830365214511785395607469671202006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082P01U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082P01AtanArgument_exact : q11EdgeS005G031082P01U / q11EdgeS005G031082Y = q11EdgeS005G031082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G031082P01U = N3.frac (-94601722653174584257) (227662832308024722500) := by simp only [q11EdgeS005G031082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94601722653174584257 : Int) * 91065132923209889 * (105635851182812500000 : Int) = (-94601722653174584257 : Int) * 227662832308024722500 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P01U / q11EdgeS005G031082Y) = N3.frac (-94601722653174584257) (105635851182812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082P01AtanArgument = N3.frac (-94601722653174584257) (105635851182812500000) := by simp only [q11EdgeS005G031082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-94601722653174584257 : Int) * 105635851182812500000 = (-94601722653174584257 : Int) * 105635851182812500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P01U / q11EdgeS005G031082Y) = q11EdgeS005G031082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082P01LogK : Int := -1
def q11EdgeS005G031082P01LogDown : Rat := ((13330409933 : Rat) / 17179869184)
def q11EdgeS005G031082P01LogUp : Rat := ((853146235713 : Rat) / 1099511627776)
def q11EdgeS005G031082P01LogY : Rat := ((-3849459251 : Rat) / 30510279117)
theorem q11EdgeS005G031082P01LogK_exact : logRed q11EdgeS005G031082P01LogArgument = q11EdgeS005G031082P01LogK := by
  have hBridge1 : q11EdgeS005G031082P01LogArgument = N3.frac (20108418984065474356625028783554792242049) (51830365214511785395607469671202006250000) := by simp only [q11EdgeS005G031082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830365214511785395607469671202006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-24220902973526064613873651982605108069551 : Int) * 20108418984065474356625028783554792242049 + (9396886615564379877986465890039684700083 : Int) * 51830365214511785395607469671202006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082P01LogArgument.num = (20108418984065474356625028783554792242049 : Int) ∧ q11EdgeS005G031082P01LogArgument.den = (51830365214511785395607469671202006250000 : Nat) := N3.canonical hInt2 (-24220902973526064613873651982605108069551) (9396886615564379877986465890039684700083) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 20108418984065474356625028783554792242049 := by decide +kernel
  have hInt6 : (20108418984065474356625028783554792242049 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 20108418984065474356625028783554792242049 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 51830365214511785395607469671202006250000 := by decide +kernel
  have hInt9 : (51830365214511785395607469671202006250000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 51830365214511785395607469671202006250000 = 135 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12957591303627946348901867417800501562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20108418984065474356625028783554792242049 : Int) * 4 * (12957591303627946348901867417800501562500 : Int) = (20108418984065474356625028783554792242049 : Int) * 51830365214511785395607469671202006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082P01LogArgument / pow2z (-2 : Int)) = N3.frac (20108418984065474356625028783554792242049) (12957591303627946348901867417800501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (12957591303627946348901867417800501562500 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 12957591303627946348901867417800501562500 < (20108418984065474356625028783554792242049 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G031082P01LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 135 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082P01LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 20108418984065474356625028783554792242049 : Int) - (Nat.log2 51830365214511785395607469671202006250000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G031082P01LogArgument (-2) he hBridge43
theorem q11EdgeS005G031082P01LogDown_exact : rdn (q11EdgeS005G031082P01LogArgument / pow2z q11EdgeS005G031082P01LogK) = q11EdgeS005G031082P01LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G031082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G031082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G031082P01LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G031082P01LogArgument = N3.frac (20108418984065474356625028783554792242049) (51830365214511785395607469671202006250000) := by simp only [q11EdgeS005G031082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25915182607255892697803734835601003125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (20108418984065474356625028783554792242049 : Int) * 2 * (25915182607255892697803734835601003125000 : Int) = (20108418984065474356625028783554792242049 : Int) * 51830365214511785395607469671202006250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P01LogArgument / pow2z q11EdgeS005G031082P01LogK) = N3.frac (20108418984065474356625028783554792242049) (25915182607255892697803734835601003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (25915182607255892697803734835601003125000 : Nat) := by decide +kernel
  have hInt18 : (853146235712 : Int) * 25915182607255892697803734835601003125000 ≤ (20108418984065474356625028783554792242049 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (20108418984065474356625028783554792242049 : Int) * 1099511627776 < ((853146235712 : Int)+1) * 25915182607255892697803734835601003125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G031082P01LogArgument / pow2z q11EdgeS005G031082P01LogK)) = N3.frac (853146235712) 1099511627776 := root129_rdn_cert (853146235712 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P01LogDown = N3.frac (13330409933) (17179869184) := by simp only [q11EdgeS005G031082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (853146235712 : Int) * 17179869184 = (13330409933 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G031082P01LogArgument / pow2z q11EdgeS005G031082P01LogK)) = q11EdgeS005G031082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G031082P01LogUp_exact : rup (q11EdgeS005G031082P01LogArgument / pow2z q11EdgeS005G031082P01LogK) = q11EdgeS005G031082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G031082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G031082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G031082P01LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G031082P01LogArgument = N3.frac (20108418984065474356625028783554792242049) (51830365214511785395607469671202006250000) := by simp only [q11EdgeS005G031082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25915182607255892697803734835601003125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20108418984065474356625028783554792242049 : Int) * 2 * (25915182607255892697803734835601003125000 : Int) = (20108418984065474356625028783554792242049 : Int) * 51830365214511785395607469671202006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082P01LogArgument / pow2z q11EdgeS005G031082P01LogK) = N3.frac (20108418984065474356625028783554792242049) (25915182607255892697803734835601003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (25915182607255892697803734835601003125000 : Nat) := by decide +kernel
  have hInt25 : ((853146235713 : Int)-1) * 25915182607255892697803734835601003125000 < (20108418984065474356625028783554792242049 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (20108418984065474356625028783554792242049 : Int) * 1099511627776 ≤ (853146235713 : Int) * 25915182607255892697803734835601003125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G031082P01LogArgument / pow2z q11EdgeS005G031082P01LogK)) = N3.frac (853146235713) 1099511627776 := root129_rup_cert (853146235713 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G031082P01LogUp = N3.frac (853146235713) (1099511627776) := by simp only [q11EdgeS005G031082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (853146235713 : Int) * 1099511627776 = (853146235713 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G031082P01LogArgument / pow2z q11EdgeS005G031082P01LogK)) = q11EdgeS005G031082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G031082P01LogY_exact : logCoordinate q11EdgeS005G031082P01LogDown = q11EdgeS005G031082P01LogY := by
  have hBridge1 : q11EdgeS005G031082P01LogDown = N3.frac (13330409933) (17179869184) := by simp only [q11EdgeS005G031082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((13330409933 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-3849459251 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082P01LogDown - (1 : Rat)) = N3.frac (-3849459251) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((13330409933 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (30510279117 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P01LogDown + (1 : Rat)) = N3.frac (30510279117) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-3849459251 : Int) * 17179869184 * (30510279117 : Int) = (-3849459251 : Int) * 17179869184 * (30510279117 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082P01LogDown - (1 : Rat)) / (q11EdgeS005G031082P01LogDown + (1 : Rat))) = N3.frac (-3849459251) (30510279117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082P01LogDown = ((q11EdgeS005G031082P01LogDown - (1 : Rat)) / (q11EdgeS005G031082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082P01LogDown = N3.frac (-3849459251) (30510279117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-3849459251 : Int) * 30510279117 = (-3849459251 : Int) * 30510279117 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082P01LogDown = q11EdgeS005G031082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082P01LogH0 : Rat := ((24595200651649582542726586876689713561743681423817313264375580091270015460879532026150072083813642678403268 : Rat) / 24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715)
def q11EdgeS005G031082P01LogH1 : Rat := ((8844878894946470483625321993146234925243121708764359149707751388386120918272864699553 : Rat) / 26280733970150792504784805308707602996344899834325710582434198305642795761722081314435)
def q11EdgeS005G031082P01LogH2 : Rat := ((5711453379812775784147392416230083109247857079828914274583013408 : Rat) / 28232226437242612253744552361398112262764942487610156284088691915)
def q11EdgeS005G031082P01LogH3 : Rat := ((877400675225561998464238438647060355650005 : Rat) / 6065725641521475005617286808200619610477047)
def q11EdgeS005G031082P01LogH4 : Rat := ((104777913924198935612 : Rat) / 930877131797246299689)
def q11EdgeS005G031082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P01LogP1 : Rat := ((14818336525109481001 : Rat) / 930877131797246299689)
def q11EdgeS005G031082P01LogP2 : Rat := ((219583097371393728256835709139579962001 : Rat) / 866532234503067857945326686885802801496721)
def q11EdgeS005G031082P01LogP3 : Rat := ((3253856232075195350887093823801994432606676449484411443001 : Rat) / 806635041064074635821272924611374636078998356788861608116819769)
def q11EdgeS005G031082P01LogP4 : Rat := ((48216736651214979251958094254632673738352924566530377480922353210200603924001 : Rat) / 750878113432879785850994437391645799895568566695020302355262808732651307477773751841)
def q11EdgeS005G031082P01LogP5 : Rat := ((714491829840283929269936209657514603084492969452968175420410434087185849336810667964929157405001 : Rat) / 698975264561726493572688709712966418706398961827323233469605926379515440885536086941818947437767801477449)
def q11EdgeS005G031082P01LogP6 : Rat := ((10587580379014587546208448274688692199047270396268435561368048544191421235845518176172786370288279613008311071886001 : Rat) / 650660089472441373989610667387800928714087747544391971404814550108142512436821569944200052427750840159254453652703962429213361)
theorem q11EdgeS005G031082P01LogH6_exact : hsum (q11EdgeS005G031082P01LogY ^ 2) 6 0 = q11EdgeS005G031082P01LogH6 := by
  have hBridge1 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge8 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082P01LogH5_exact : hsum (q11EdgeS005G031082P01LogY ^ 2) 5 1 = q11EdgeS005G031082P01LogH5 := by
  have hBridge1 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge8 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14818336525109481001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 930877131797246299689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH6)) = q11EdgeS005G031082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P01LogY ^ 2) 5 0 q11EdgeS005G031082P01LogH6 q11EdgeS005G031082P01LogH5 q11EdgeS005G031082P01LogH6_exact hBridge32
theorem q11EdgeS005G031082P01LogH4_exact : hsum (q11EdgeS005G031082P01LogY ^ 2) 4 2 = q11EdgeS005G031082P01LogH4 := by
  have hBridge1 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge8 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P01LogH4 = N3.frac (104777913924198935612) (930877131797246299689) := by simp only [q11EdgeS005G031082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14818336525109481001 : Int) * (1 : Int) * (930877131797246299689 : Int) = (1347121502282680091 : Int) * 930877131797246299689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH5) = N3.frac (1347121502282680091) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 930877131797246299689 + (1347121502282680091 : Int) * 9) * (930877131797246299689 : Int) = (104777913924198935612 : Int) * 9 * 930877131797246299689 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH5)) = N3.frac (104777913924198935612) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (104777913924198935612 : Int) * 930877131797246299689 = (104777913924198935612 : Int) * 930877131797246299689 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH5)) = q11EdgeS005G031082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P01LogY ^ 2) 4 1 q11EdgeS005G031082P01LogH5 q11EdgeS005G031082P01LogH4 q11EdgeS005G031082P01LogH5_exact hBridge32
theorem q11EdgeS005G031082P01LogH3_exact : hsum (q11EdgeS005G031082P01LogY ^ 2) 3 3 = q11EdgeS005G031082P01LogH3 := by
  have hBridge1 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge8 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P01LogH3 = N3.frac (877400675225561998464238438647060355650005) (6065725641521475005617286808200619610477047) := by simp only [q11EdgeS005G031082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P01LogH4 = N3.frac (104777913924198935612) (930877131797246299689) := by simp only [q11EdgeS005G031082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (866532234503067857945326686885802801496721 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14818336525109481001 : Int) * (104777913924198935612 : Int) * (866532234503067857945326686885802801496721 : Int) = (1552634388927734359844535965893936307612 : Int) * 930877131797246299689 * 930877131797246299689 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH4) = N3.frac (1552634388927734359844535965893936307612) (866532234503067857945326686885802801496721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (866532234503067857945326686885802801496721 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6065725641521475005617286808200619610477047 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 866532234503067857945326686885802801496721 + (1552634388927734359844535965893936307612 : Int) * 7) * (6065725641521475005617286808200619610477047 : Int) = (877400675225561998464238438647060355650005 : Int) * 7 * 866532234503067857945326686885802801496721 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH4)) = N3.frac (877400675225561998464238438647060355650005) (6065725641521475005617286808200619610477047) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6065725641521475005617286808200619610477047 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6065725641521475005617286808200619610477047 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (877400675225561998464238438647060355650005 : Int) * 6065725641521475005617286808200619610477047 = (877400675225561998464238438647060355650005 : Int) * 6065725641521475005617286808200619610477047 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH4)) = q11EdgeS005G031082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P01LogY ^ 2) 3 2 q11EdgeS005G031082P01LogH4 q11EdgeS005G031082P01LogH3 q11EdgeS005G031082P01LogH4_exact hBridge32
theorem q11EdgeS005G031082P01LogH2_exact : hsum (q11EdgeS005G031082P01LogY ^ 2) 2 4 = q11EdgeS005G031082P01LogH2 := by
  have hBridge1 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge8 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P01LogH2 = N3.frac (5711453379812775784147392416230083109247857079828914274583013408) (28232226437242612253744552361398112262764942487610156284088691915) := by simp only [q11EdgeS005G031082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P01LogH3 = N3.frac (877400675225561998464238438647060355650005) (6065725641521475005617286808200619610477047) := by simp only [q11EdgeS005G031082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6065725641521475005617286808200619610477047 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5646445287448522450748910472279622452552988497522031256817738383 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14818336525109481001 : Int) * (877400675225561998464238438647060355650005 : Int) * (5646445287448522450748910472279622452552988497522031256817738383 : Int) = (13001618472850666679696388790092131338973716461376603553055005 : Int) * 930877131797246299689 * 6065725641521475005617286808200619610477047 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH3) = N3.frac (13001618472850666679696388790092131338973716461376603553055005) (5646445287448522450748910472279622452552988497522031256817738383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5646445287448522450748910472279622452552988497522031256817738383 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28232226437242612253744552361398112262764942487610156284088691915 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5646445287448522450748910472279622452552988497522031256817738383 + (13001618472850666679696388790092131338973716461376603553055005 : Int) * 5) * (28232226437242612253744552361398112262764942487610156284088691915 : Int) = (5711453379812775784147392416230083109247857079828914274583013408 : Int) * 5 * 5646445287448522450748910472279622452552988497522031256817738383 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH3)) = N3.frac (5711453379812775784147392416230083109247857079828914274583013408) (28232226437242612253744552361398112262764942487610156284088691915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28232226437242612253744552361398112262764942487610156284088691915 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28232226437242612253744552361398112262764942487610156284088691915 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5711453379812775784147392416230083109247857079828914274583013408 : Int) * 28232226437242612253744552361398112262764942487610156284088691915 = (5711453379812775784147392416230083109247857079828914274583013408 : Int) * 28232226437242612253744552361398112262764942487610156284088691915 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH3)) = q11EdgeS005G031082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P01LogY ^ 2) 2 3 q11EdgeS005G031082P01LogH3 q11EdgeS005G031082P01LogH2 q11EdgeS005G031082P01LogH3_exact hBridge32
theorem q11EdgeS005G031082P01LogH1_exact : hsum (q11EdgeS005G031082P01LogY ^ 2) 1 5 = q11EdgeS005G031082P01LogH1 := by
  have hBridge1 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge8 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P01LogH1 = N3.frac (8844878894946470483625321993146234925243121708764359149707751388386120918272864699553) (26280733970150792504784805308707602996344899834325710582434198305642795761722081314435) := by simp only [q11EdgeS005G031082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P01LogH2 = N3.frac (5711453379812775784147392416230083109247857079828914274583013408) (28232226437242612253744552361398112262764942487610156284088691915) := by simp only [q11EdgeS005G031082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28232226437242612253744552361398112262764942487610156284088691915 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14818336525109481001 : Int) * (5711453379812775784147392416230083109247857079828914274583013408 : Int) * (26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 : Int) = (84634238229539648697053556910367259794821763989122288896351953171855664365504261408 : Int) * 930877131797246299689 * 28232226437242612253744552361398112262764942487610156284088691915 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH2) = N3.frac (84634238229539648697053556910367259794821763989122288896351953171855664365504261408) (26280733970150792504784805308707602996344899834325710582434198305642795761722081314435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 + (84634238229539648697053556910367259794821763989122288896351953171855664365504261408 : Int) * 3) * (26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 : Int) = (8844878894946470483625321993146234925243121708764359149707751388386120918272864699553 : Int) * 3 * 26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH2)) = N3.frac (8844878894946470483625321993146234925243121708764359149707751388386120918272864699553) (26280733970150792504784805308707602996344899834325710582434198305642795761722081314435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8844878894946470483625321993146234925243121708764359149707751388386120918272864699553 : Int) * 26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 = (8844878894946470483625321993146234925243121708764359149707751388386120918272864699553 : Int) * 26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH2)) = q11EdgeS005G031082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P01LogY ^ 2) 1 4 q11EdgeS005G031082P01LogH2 q11EdgeS005G031082P01LogH1 q11EdgeS005G031082P01LogH2_exact hBridge32
theorem q11EdgeS005G031082P01LogH0_exact : hsum (q11EdgeS005G031082P01LogY ^ 2) 0 6 = q11EdgeS005G031082P01LogH0 := by
  have hBridge1 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge8 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P01LogH0 = N3.frac (24595200651649582542726586876689713561743681423817313264375580091270015460879532026150072083813642678403268) (24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715) := by simp only [q11EdgeS005G031082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P01LogH1 = N3.frac (8844878894946470483625321993146234925243121708764359149707751388386120918272864699553) (26280733970150792504784805308707602996344899834325710582434198305642795761722081314435) := by simp only [q11EdgeS005G031082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14818336525109481001 : Int) * (8844878894946470483625321993146234925243121708764359149707751388386120918272864699553 : Int) * (24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 : Int) = (131066391989155267682482036735888907019717759861000092939372667986975029885768983186408923491769626692553 : Int) * 930877131797246299689 * 26280733970150792504784805308707602996344899834325710582434198305642795761722081314435 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH1) = N3.frac (131066391989155267682482036735888907019717759861000092939372667986975029885768983186408923491769626692553) (24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 + (131066391989155267682482036735888907019717759861000092939372667986975029885768983186408923491769626692553 : Int) * 1) * (24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 : Int) = (24595200651649582542726586876689713561743681423817313264375580091270015460879532026150072083813642678403268 : Int) * 1 * 24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH1)) = N3.frac (24595200651649582542726586876689713561743681423817313264375580091270015460879532026150072083813642678403268) (24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24595200651649582542726586876689713561743681423817313264375580091270015460879532026150072083813642678403268 : Int) * 24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 = (24595200651649582542726586876689713561743681423817313264375580091270015460879532026150072083813642678403268 : Int) * 24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P01LogY ^ 2) * q11EdgeS005G031082P01LogH1)) = q11EdgeS005G031082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P01LogY ^ 2) 0 5 q11EdgeS005G031082P01LogH1 q11EdgeS005G031082P01LogH0 q11EdgeS005G031082P01LogH1_exact hBridge32
theorem q11EdgeS005G031082P01LogP0_exact : (q11EdgeS005G031082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P01LogP0 := by
  have hBridge1 : q11EdgeS005G031082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082P01LogP1_exact : (q11EdgeS005G031082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P01LogP1 := by
  have hBridge1 : q11EdgeS005G031082P01LogP1 = N3.frac (14818336525109481001) (930877131797246299689) := by simp only [q11EdgeS005G031082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge10 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (14818336525109481001 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 1 * 930877131797246299689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P01LogP0 * (q11EdgeS005G031082P01LogY ^ 2)) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14818336525109481001 : Int) * 930877131797246299689 = (14818336525109481001 : Int) * 930877131797246299689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P01LogP0 * (q11EdgeS005G031082P01LogY ^ 2)) = q11EdgeS005G031082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P01LogY ^ 2) 0 q11EdgeS005G031082P01LogP0 q11EdgeS005G031082P01LogP1 q11EdgeS005G031082P01LogP0_exact hBridge19
theorem q11EdgeS005G031082P01LogP2_exact : (q11EdgeS005G031082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P01LogP2 := by
  have hBridge1 : q11EdgeS005G031082P01LogP2 = N3.frac (219583097371393728256835709139579962001) (866532234503067857945326686885802801496721) := by simp only [q11EdgeS005G031082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P01LogP1 = N3.frac (14818336525109481001) (930877131797246299689) := by simp only [q11EdgeS005G031082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge10 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge9.trans hBridge8
  have hInt11 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (866532234503067857945326686885802801496721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14818336525109481001 : Int) * (14818336525109481001 : Int) * (866532234503067857945326686885802801496721 : Int) = (219583097371393728256835709139579962001 : Int) * 930877131797246299689 * 930877131797246299689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P01LogP1 * (q11EdgeS005G031082P01LogY ^ 2)) = N3.frac (219583097371393728256835709139579962001) (866532234503067857945326686885802801496721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (866532234503067857945326686885802801496721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (866532234503067857945326686885802801496721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (219583097371393728256835709139579962001 : Int) * 866532234503067857945326686885802801496721 = (219583097371393728256835709139579962001 : Int) * 866532234503067857945326686885802801496721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P01LogP1 * (q11EdgeS005G031082P01LogY ^ 2)) = q11EdgeS005G031082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P01LogY ^ 2) 1 q11EdgeS005G031082P01LogP1 q11EdgeS005G031082P01LogP2 q11EdgeS005G031082P01LogP1_exact hBridge19
theorem q11EdgeS005G031082P01LogP3_exact : (q11EdgeS005G031082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P01LogP3 := by
  have hBridge1 : q11EdgeS005G031082P01LogP3 = N3.frac (3253856232075195350887093823801994432606676449484411443001) (806635041064074635821272924611374636078998356788861608116819769) := by simp only [q11EdgeS005G031082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P01LogP2 = N3.frac (219583097371393728256835709139579962001) (866532234503067857945326686885802801496721) := by simp only [q11EdgeS005G031082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge10 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge9.trans hBridge8
  have hInt11 : (866532234503067857945326686885802801496721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (806635041064074635821272924611374636078998356788861608116819769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (219583097371393728256835709139579962001 : Int) * (14818336525109481001 : Int) * (806635041064074635821272924611374636078998356788861608116819769 : Int) = (3253856232075195350887093823801994432606676449484411443001 : Int) * 866532234503067857945326686885802801496721 * 930877131797246299689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P01LogP2 * (q11EdgeS005G031082P01LogY ^ 2)) = N3.frac (3253856232075195350887093823801994432606676449484411443001) (806635041064074635821272924611374636078998356788861608116819769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806635041064074635821272924611374636078998356788861608116819769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (806635041064074635821272924611374636078998356788861608116819769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3253856232075195350887093823801994432606676449484411443001 : Int) * 806635041064074635821272924611374636078998356788861608116819769 = (3253856232075195350887093823801994432606676449484411443001 : Int) * 806635041064074635821272924611374636078998356788861608116819769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P01LogP2 * (q11EdgeS005G031082P01LogY ^ 2)) = q11EdgeS005G031082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P01LogY ^ 2) 2 q11EdgeS005G031082P01LogP2 q11EdgeS005G031082P01LogP3 q11EdgeS005G031082P01LogP2_exact hBridge19
theorem q11EdgeS005G031082P01LogP4_exact : (q11EdgeS005G031082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P01LogP4 := by
  have hBridge1 : q11EdgeS005G031082P01LogP4 = N3.frac (48216736651214979251958094254632673738352924566530377480922353210200603924001) (750878113432879785850994437391645799895568566695020302355262808732651307477773751841) := by simp only [q11EdgeS005G031082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P01LogP3 = N3.frac (3253856232075195350887093823801994432606676449484411443001) (806635041064074635821272924611374636078998356788861608116819769) := by simp only [q11EdgeS005G031082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge10 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge9.trans hBridge8
  have hInt11 : (806635041064074635821272924611374636078998356788861608116819769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (750878113432879785850994437391645799895568566695020302355262808732651307477773751841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3253856232075195350887093823801994432606676449484411443001 : Int) * (14818336525109481001 : Int) * (750878113432879785850994437391645799895568566695020302355262808732651307477773751841 : Int) = (48216736651214979251958094254632673738352924566530377480922353210200603924001 : Int) * 806635041064074635821272924611374636078998356788861608116819769 * 930877131797246299689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P01LogP3 * (q11EdgeS005G031082P01LogY ^ 2)) = N3.frac (48216736651214979251958094254632673738352924566530377480922353210200603924001) (750878113432879785850994437391645799895568566695020302355262808732651307477773751841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (750878113432879785850994437391645799895568566695020302355262808732651307477773751841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (750878113432879785850994437391645799895568566695020302355262808732651307477773751841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (48216736651214979251958094254632673738352924566530377480922353210200603924001 : Int) * 750878113432879785850994437391645799895568566695020302355262808732651307477773751841 = (48216736651214979251958094254632673738352924566530377480922353210200603924001 : Int) * 750878113432879785850994437391645799895568566695020302355262808732651307477773751841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P01LogP3 * (q11EdgeS005G031082P01LogY ^ 2)) = q11EdgeS005G031082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P01LogY ^ 2) 3 q11EdgeS005G031082P01LogP3 q11EdgeS005G031082P01LogP4 q11EdgeS005G031082P01LogP3_exact hBridge19
theorem q11EdgeS005G031082P01LogP5_exact : (q11EdgeS005G031082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P01LogP5 := by
  have hBridge1 : q11EdgeS005G031082P01LogP5 = N3.frac (714491829840283929269936209657514603084492969452968175420410434087185849336810667964929157405001) (698975264561726493572688709712966418706398961827323233469605926379515440885536086941818947437767801477449) := by simp only [q11EdgeS005G031082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P01LogP4 = N3.frac (48216736651214979251958094254632673738352924566530377480922353210200603924001) (750878113432879785850994437391645799895568566695020302355262808732651307477773751841) := by simp only [q11EdgeS005G031082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge10 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge9.trans hBridge8
  have hInt11 : (750878113432879785850994437391645799895568566695020302355262808732651307477773751841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (698975264561726493572688709712966418706398961827323233469605926379515440885536086941818947437767801477449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (48216736651214979251958094254632673738352924566530377480922353210200603924001 : Int) * (14818336525109481001 : Int) * (698975264561726493572688709712966418706398961827323233469605926379515440885536086941818947437767801477449 : Int) = (714491829840283929269936209657514603084492969452968175420410434087185849336810667964929157405001 : Int) * 750878113432879785850994437391645799895568566695020302355262808732651307477773751841 * 930877131797246299689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P01LogP4 * (q11EdgeS005G031082P01LogY ^ 2)) = N3.frac (714491829840283929269936209657514603084492969452968175420410434087185849336810667964929157405001) (698975264561726493572688709712966418706398961827323233469605926379515440885536086941818947437767801477449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (698975264561726493572688709712966418706398961827323233469605926379515440885536086941818947437767801477449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (698975264561726493572688709712966418706398961827323233469605926379515440885536086941818947437767801477449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (714491829840283929269936209657514603084492969452968175420410434087185849336810667964929157405001 : Int) * 698975264561726493572688709712966418706398961827323233469605926379515440885536086941818947437767801477449 = (714491829840283929269936209657514603084492969452968175420410434087185849336810667964929157405001 : Int) * 698975264561726493572688709712966418706398961827323233469605926379515440885536086941818947437767801477449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P01LogP4 * (q11EdgeS005G031082P01LogY ^ 2)) = q11EdgeS005G031082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P01LogY ^ 2) 4 q11EdgeS005G031082P01LogP4 q11EdgeS005G031082P01LogP5 q11EdgeS005G031082P01LogP4_exact hBridge19
theorem q11EdgeS005G031082P01LogP6_exact : (q11EdgeS005G031082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P01LogP6 := by
  have hBridge1 : q11EdgeS005G031082P01LogP6 = N3.frac (10587580379014587546208448274688692199047270396268435561368048544191421235845518176172786370288279613008311071886001) (650660089472441373989610667387800928714087747544391971404814550108142512436821569944200052427750840159254453652703962429213361) := by simp only [q11EdgeS005G031082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P01LogP5 = N3.frac (714491829840283929269936209657514603084492969452968175420410434087185849336810667964929157405001) (698975264561726493572688709712966418706398961827323233469605926379515440885536086941818947437767801477449) := by simp only [q11EdgeS005G031082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge10 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge9.trans hBridge8
  have hInt11 : (698975264561726493572688709712966418706398961827323233469605926379515440885536086941818947437767801477449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (650660089472441373989610667387800928714087747544391971404814550108142512436821569944200052427750840159254453652703962429213361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (714491829840283929269936209657514603084492969452968175420410434087185849336810667964929157405001 : Int) * (14818336525109481001 : Int) * (650660089472441373989610667387800928714087747544391971404814550108142512436821569944200052427750840159254453652703962429213361 : Int) = (10587580379014587546208448274688692199047270396268435561368048544191421235845518176172786370288279613008311071886001 : Int) * 698975264561726493572688709712966418706398961827323233469605926379515440885536086941818947437767801477449 * 930877131797246299689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P01LogP5 * (q11EdgeS005G031082P01LogY ^ 2)) = N3.frac (10587580379014587546208448274688692199047270396268435561368048544191421235845518176172786370288279613008311071886001) (650660089472441373989610667387800928714087747544391971404814550108142512436821569944200052427750840159254453652703962429213361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (650660089472441373989610667387800928714087747544391971404814550108142512436821569944200052427750840159254453652703962429213361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (650660089472441373989610667387800928714087747544391971404814550108142512436821569944200052427750840159254453652703962429213361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10587580379014587546208448274688692199047270396268435561368048544191421235845518176172786370288279613008311071886001 : Int) * 650660089472441373989610667387800928714087747544391971404814550108142512436821569944200052427750840159254453652703962429213361 = (10587580379014587546208448274688692199047270396268435561368048544191421235845518176172786370288279613008311071886001 : Int) * 650660089472441373989610667387800928714087747544391971404814550108142512436821569944200052427750840159254453652703962429213361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P01LogP5 * (q11EdgeS005G031082P01LogY ^ 2)) = q11EdgeS005G031082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P01LogY ^ 2) 5 q11EdgeS005G031082P01LogP5 q11EdgeS005G031082P01LogP6 q11EdgeS005G031082P01LogP5_exact hBridge19
def q11EdgeS005G031082P01LogPositive : QI := ⟨((-32533092085 : Rat) / 34359738368), ((-260264736677 : Rat) / 274877906944)⟩
theorem q11EdgeS005G031082P01LogPositive_exact : logPos q11EdgeS005G031082P01LogArgument q11EdgeS005G031082P01LogK = q11EdgeS005G031082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082P01LogArgument q11EdgeS005G031082P01LogK q11EdgeS005G031082P01LogDown q11EdgeS005G031082P01LogUp q11EdgeS005G031082P01LogY q11EdgeS005G031082P01LogH0 q11EdgeS005G031082P01LogP6 q11EdgeS005G031082P01LogPositive
    q11EdgeS005G031082P01LogDown_exact q11EdgeS005G031082P01LogUp_exact q11EdgeS005G031082P01LogY_exact q11EdgeS005G031082P01LogH0_exact q11EdgeS005G031082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P01LogDown = N3.frac (13330409933) (17179869184) := by simp only [q11EdgeS005G031082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P01LogUp = N3.frac (853146235713) (1099511627776) := by simp only [q11EdgeS005G031082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P01LogY = N3.frac (-3849459251) (30510279117) := by simp only [q11EdgeS005G031082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082P01LogH0 = N3.frac (24595200651649582542726586876689713561743681423817313264375580091270015460879532026150072083813642678403268) (24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715) := by simp only [q11EdgeS005G031082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P01LogP6 = N3.frac (10587580379014587546208448274688692199047270396268435561368048544191421235845518176172786370288279613008311071886001) (650660089472441373989610667387800928714087747544391971404814550108142512436821569944200052427750840159254453652703962429213361) := by simp only [q11EdgeS005G031082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 17179869184 < (13330409933 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (30510279117 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-3849459251 : Int) * 1 < (0 : Int) * 30510279117 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G031082P01LogY) = N3.frac (3849459251) (30510279117) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3849459251) (30510279117))
  have hInt18 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-3849459251 : Int) * (24595200651649582542726586876689713561743681423817313264375580091270015460879532026150072083813642678403268 : Int) * (746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655 : Int) = (-94678222678693713929386962616128414126794374147710408279515585520830785354795743154614168897353274168387877911232268 : Int) * 30510279117 * 24464134259660427275044104839953824654723963663956313171436207423283040430993763042963663160321873051710715 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogH0) = N3.frac (-94678222678693713929386962616128414126794374147710408279515585520830785354795743154614168897353274168387877911232268) (746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-94678222678693713929386962616128414126794374147710408279515585520830785354795743154614168897353274168387877911232268 : Int) * (746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655 : Int) = (-189356445357387427858773925232256828253588748295420816559031171041661570709591486309228337794706548336775755822464536 : Int) * 1 * 746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogH0)) = N3.frac (-189356445357387427858773925232256828253588748295420816559031171041661570709591486309228337794706548336775755822464536) (746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (650660089472441373989610667387800928714087747544391971404814550108142512436821569944200052427750840159254453652703962429213361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19851820940096379599842005320162455615898637067609230395614774521422210588861069927323681714856711609790106111569338075487180998855682237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3849459251 : Int) * (10587580379014587546208448274688692199047270396268435561368048544191421235845518176172786370288279613008311071886001 : Int) * (19851820940096379599842005320162455615898637067609230395614774521422210588861069927323681714856711609790106111569338075487180998855682237 : Int) = (40756459235703790293701501185355375330714048413213965151005612684254748791163382750156980267552929493169542995557292566845251 : Int) * 30510279117 * 650660089472441373989610667387800928714087747544391971404814550108142512436821569944200052427750840159254453652703962429213361 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G031082P01LogY) * q11EdgeS005G031082P01LogP6) = N3.frac (40756459235703790293701501185355375330714048413213965151005612684254748791163382750156980267552929493169542995557292566845251) (19851820940096379599842005320162455615898637067609230395614774521422210588861069927323681714856711609790106111569338075487180998855682237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (30510279117 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-3849459251 : Int) * (-3849459251 : Int) * (930877131797246299689 : Int) = (14818336525109481001 : Int) * 30510279117 * 30510279117 := by decide +kernel
  have hBridge37 : (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) = N3.frac (14818336525109481001) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G031082P01LogY ^ 2) = (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogY) := pow_two q11EdgeS005G031082P01LogY
  have hBridge39 : (q11EdgeS005G031082P01LogY ^ 2) = N3.frac (14818336525109481001) (930877131797246299689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 930877131797246299689 - (14818336525109481001 : Int) * 1) * (930877131797246299689 : Int) = (916058795272136818688 : Int) * 1 * 930877131797246299689 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G031082P01LogY ^ 2)) = N3.frac (916058795272136818688) (930877131797246299689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19851820940096379599842005320162455615898637067609230395614774521422210588861069927323681714856711609790106111569338075487180998855682237 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (930877131797246299689 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (19535806126456466712937633931136186067043143316265179373631863622387687889869236121304416380728534884784783056219132608913027199039176704 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (916058795272136818688 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (40756459235703790293701501185355375330714048413213965151005612684254748791163382750156980267552929493169542995557292566845251 : Int) * 930877131797246299689 * (19535806126456466712937633931136186067043143316265179373631863622387687889869236121304416380728534884784783056219132608913027199039176704 : Int) = (40756459235703790293701501185355375330714048413213965151005612684254748791163382750156980267552929493169542995557292566845251 : Int) * 19851820940096379599842005320162455615898637067609230395614774521422210588861069927323681714856711609790106111569338075487180998855682237 * (916058795272136818688 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G031082P01LogY) * q11EdgeS005G031082P01LogP6) / ((1 : Rat) - (q11EdgeS005G031082P01LogY ^ 2))) = N3.frac (40756459235703790293701501185355375330714048413213965151005612684254748791163382750156980267552929493169542995557292566845251) (19535806126456466712937633931136186067043143316265179373631863622387687889869236121304416380728534884784783056219132608913027199039176704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19535806126456466712937633931136186067043143316265179373631863622387687889869236121304416380728534884784783056219132608913027199039176704 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (9767903063228233356468816965568093033521571658132589686815931811193843944934618060652208190364267442392391528109566304456513599519588352 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (40756459235703790293701501185355375330714048413213965151005612684254748791163382750156980267552929493169542995557292566845251 : Int) * (9767903063228233356468816965568093033521571658132589686815931811193843944934618060652208190364267442392391528109566304456513599519588352 : Int) = (40756459235703790293701501185355375330714048413213965151005612684254748791163382750156980267552929493169542995557292566845251 : Int) * 1 * 19535806126456466712937633931136186067043143316265179373631863622387687889869236121304416380728534884784783056219132608913027199039176704 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G031082P01LogY) * q11EdgeS005G031082P01LogP6) / ((1 : Rat) - (q11EdgeS005G031082P01LogY ^ 2)))) = N3.frac (40756459235703790293701501185355375330714048413213965151005612684254748791163382750156980267552929493169542995557292566845251) (9767903063228233356468816965568093033521571658132589686815931811193843944934618060652208190364267442392391528109566304456513599519588352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G031082P01LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G031082P01LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G031082P01LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G031082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((853146235713 : Int) * 17179869184 - (13330409933 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge71 : (q11EdgeS005G031082P01LogUp - q11EdgeS005G031082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (853146235712 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (13330409933 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 17179869184 * (853146235712 : Int) = (1 : Int) * 1099511627776 * (13330409933 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P01LogUp - q11EdgeS005G031082P01LogDown) / q11EdgeS005G031082P01LogDown) = N3.frac (1) (853146235712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (9767903063228233356468816965568093033521571658132589686815931811193843944934618060652208190364267442392391528109566304456513599519588352 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (341876607212988167476408593794883256173255008034640639038557613391784538072711632122827286662749360483733703483834820655977975983185592320 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-189356445357387427858773925232256828253588748295420816559031171041661570709591486309228337794706548336775755822464536 : Int) * 9767903063228233356468816965568093033521571658132589686815931811193843944934618060652208190364267442392391528109566304456513599519588352 - (40756459235703790293701501185355375330714048413213965151005612684254748791163382750156980267552929493169542995557292566845251 : Int) * 746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655) * (341876607212988167476408593794883256173255008034640639038557613391784538072711632122827286662749360483733703483834820655977975983185592320 : Int) = (-86730818606977742148292329631407115032196042110854158752047461144509879996319237634262767552432866565177215919677208306427661115210608169 : Int) * 746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655 * 9767903063228233356468816965568093033521571658132589686815931811193843944934618060652208190364267442392391528109566304456513599519588352 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P01LogY) * q11EdgeS005G031082P01LogP6) / ((1 : Rat) - (q11EdgeS005G031082P01LogY ^ 2))))) = N3.frac (-86730818606977742148292329631407115032196042110854158752047461144509879996319237634262767552432866565177215919677208306427661115210608169) (341876607212988167476408593794883256173255008034640639038557613391784538072711632122827286662749360483733703483834820655977975983185592320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G031082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (341876607212988167476408593794883256173255008034640639038557613391784538072711632122827286662749360483733703483834820655977975983185592320 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (32603893967913452861443385486114812486005307010139526275497208918741658980628169262202004114413200424550409649260980668638036344832000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-86730818606977742148292329631407115032196042110854158752047461144509879996319237634262767552432866565177215919677208306427661115210608169 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 341876607212988167476408593794883256173255008034640639038557613391784538072711632122827286662749360483733703483834820655977975983185592320) * (32603893967913452861443385486114812486005307010139526275497208918741658980628169262202004114413200424550409649260980668638036344832000000000000000000000 : Int) = (-30870592593771014444025552083401332544877578931242303286094332773536487635813174631472647777659750942480778086767137583074140407893901290467823682493401 : Int) * 341876607212988167476408593794883256173255008034640639038557613391784538072711632122827286662749360483733703483834820655977975983185592320 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P01LogY) * q11EdgeS005G031082P01LogP6) / ((1 : Rat) - (q11EdgeS005G031082P01LogY ^ 2))))) + ((q11EdgeS005G031082P01LogK : Rat) * L2.hi)) = N3.frac (-30870592593771014444025552083401332544877578931242303286094332773536487635813174631472647777659750942480778086767137583074140407893901290467823682493401) (32603893967913452861443385486114812486005307010139526275497208918741658980628169262202004114413200424550409649260980668638036344832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9767903063228233356468816965568093033521571658132589686815931811193843944934618060652208190364267442392391528109566304456513599519588352 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (113958869070996055825469531264961085391085002678213546346185871130594846024237210707609095554249786827911234494611606885325991994395197440 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-189356445357387427858773925232256828253588748295420816559031171041661570709591486309228337794706548336775755822464536 : Int) * 9767903063228233356468816965568093033521571658132589686815931811193843944934618060652208190364267442392391528109566304456513599519588352 + (40756459235703790293701501185355375330714048413213965151005612684254748791163382750156980267552929493169542995557292566845251 : Int) * 746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655) * (113958869070996055825469531264961085391085002678213546346185871130594846024237210707609095554249786827911234494611606885325991994395197440 : Int) = (-28910272868041596667264354770282669983073721945901391787707494527979829036140468406293776919973959315482836951718446765579550211843813533 : Int) * 746407564618001789801075367152401803607304283975873107354782160244272928042015688126980625910190666367934488989638655 * 9767903063228233356468816965568093033521571658132589686815931811193843944934618060652208190364267442392391528109566304456513599519588352 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P01LogY) * q11EdgeS005G031082P01LogP6) / ((1 : Rat) - (q11EdgeS005G031082P01LogY ^ 2))))) = N3.frac (-28910272868041596667264354770282669983073721945901391787707494527979829036140468406293776919973959315482836951718446765579550211843813533) (113958869070996055825469531264961085391085002678213546346185871130594846024237210707609095554249786827911234494611606885325991994395197440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (113958869070996055825469531264961085391085002678213546346185871130594846024237210707609095554249786827911234494611606885325991994395197440 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (853146235712 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (113958869070996055825469531264961085391085002678213546346185871130594846024237210707609095554249786827911234494611606885325991994395197440 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-28910272868041596667264354770282669983073721945901391787707494527979829036140468406293776919973959315482836951718446765579550211843813533 : Int) * 853146235712 + (1 : Int) * 113958869070996055825469531264961085391085002678213546346185871130594846024237210707609095554249786827911234494611606885325991994395197440) * (113958869070996055825469531264961085391085002678213546346185871130594846024237210707609095554249786827911234494611606885325991994395197440 : Int) = (-28910272867908021830617632919446624772759107012803692340774283200932550434163244089742167807706279428669925320669499860026176457423712413 : Int) * 113958869070996055825469531264961085391085002678213546346185871130594846024237210707609095554249786827911234494611606885325991994395197440 * 853146235712 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P01LogY) * q11EdgeS005G031082P01LogP6) / ((1 : Rat) - (q11EdgeS005G031082P01LogY ^ 2))))) + ((q11EdgeS005G031082P01LogUp - q11EdgeS005G031082P01LogDown) / q11EdgeS005G031082P01LogDown)) = N3.frac (-28910272867908021830617632919446624772759107012803692340774283200932550434163244089742167807706279428669925320669499860026176457423712413) (113958869070996055825469531264961085391085002678213546346185871130594846024237210707609095554249786827911234494611606885325991994395197440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G031082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (113958869070996055825469531264961085391085002678213546346185871130594846024237210707609095554249786827911234494611606885325991994395197440 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (10867964655971150953814461828704937495335102336713175425165736306247219660209389754067334704804400141516803216420326889546012114944000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-28910272867908021830617632919446624772759107012803692340774283200932550434163244089742167807706279428669925320669499860026176457423712413 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 113958869070996055825469531264961085391085002678213546346185871130594846024237210707609095554249786827911234494611606885325991994395197440) * (10867964655971150953814461828704937495335102336713175425165736306247219660209389754067334704804400141516803216420326889546012114944000000000000000000000 : Int) = (-10290197531153573219293087817311799617270800030639182062762535231071824749604425145635051170784211798710409049567156553149624922340846018628435417205773 : Int) * 113958869070996055825469531264961085391085002678213546346185871130594846024237210707609095554249786827911234494611606885325991994395197440 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P01LogY) * q11EdgeS005G031082P01LogP6) / ((1 : Rat) - (q11EdgeS005G031082P01LogY ^ 2))))) + ((q11EdgeS005G031082P01LogUp - q11EdgeS005G031082P01LogDown) / q11EdgeS005G031082P01LogDown)) + ((q11EdgeS005G031082P01LogK : Rat) * L2.lo)) = N3.frac (-10290197531153573219293087817311799617270800030639182062762535231071824749604425145635051170784211798710409049567156553149624922340846018628435417205773) (10867964655971150953814461828704937495335102336713175425165736306247219660209389754067334704804400141516803216420326889546012114944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (32603893967913452861443385486114812486005307010139526275497208918741658980628169262202004114413200424550409649260980668638036344832000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1041058946720 : Int) * 32603893967913452861443385486114812486005307010139526275497208918741658980628169262202004114413200424550409649260980668638036344832000000000000000000000 ≤ (-30870592593771014444025552083401332544877578931242303286094332773536487635813174631472647777659750942480778086767137583074140407893901290467823682493401 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-30870592593771014444025552083401332544877578931242303286094332773536487635813174631472647777659750942480778086767137583074140407893901290467823682493401 : Int) * 1099511627776 < ((-1041058946720 : Int)+1) * 32603893967913452861443385486114812486005307010139526275497208918741658980628169262202004114413200424550409649260980668638036344832000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P01LogY) * q11EdgeS005G031082P01LogP6) / ((1 : Rat) - (q11EdgeS005G031082P01LogY ^ 2))))) + ((q11EdgeS005G031082P01LogK : Rat) * L2.hi))) = N3.frac (-1041058946720) 1099511627776 := root129_rdn_cert (-1041058946720 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10867964655971150953814461828704937495335102336713175425165736306247219660209389754067334704804400141516803216420326889546012114944000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1041058946708 : Int)-1) * 10867964655971150953814461828704937495335102336713175425165736306247219660209389754067334704804400141516803216420326889546012114944000000000000000000000 < (-10290197531153573219293087817311799617270800030639182062762535231071824749604425145635051170784211798710409049567156553149624922340846018628435417205773 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-10290197531153573219293087817311799617270800030639182062762535231071824749604425145635051170784211798710409049567156553149624922340846018628435417205773 : Int) * 1099511627776 ≤ (-1041058946708 : Int) * 10867964655971150953814461828704937495335102336713175425165736306247219660209389754067334704804400141516803216420326889546012114944000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P01LogY) * q11EdgeS005G031082P01LogP6) / ((1 : Rat) - (q11EdgeS005G031082P01LogY ^ 2))))) + ((q11EdgeS005G031082P01LogUp - q11EdgeS005G031082P01LogDown) / q11EdgeS005G031082P01LogDown)) + ((q11EdgeS005G031082P01LogK : Rat) * L2.lo))) = N3.frac (-1041058946708) 1099511627776 := root129_rup_cert (-1041058946708 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G031082P01LogPositive.lo = N3.frac (-32533092085) (34359738368) := by simp only [q11EdgeS005G031082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G031082P01LogPositive.hi = N3.frac (-260264736677) (274877906944) := by simp only [q11EdgeS005G031082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1041058946720 : Int) * 34359738368 = (-32533092085 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P01LogY) * q11EdgeS005G031082P01LogP6) / ((1 : Rat) - (q11EdgeS005G031082P01LogY ^ 2))))) + ((q11EdgeS005G031082P01LogK : Rat) * L2.hi))) = q11EdgeS005G031082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1041058946708 : Int) * 274877906944 = (-260264736677 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G031082P01LogY * q11EdgeS005G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P01LogY) * q11EdgeS005G031082P01LogP6) / ((1 : Rat) - (q11EdgeS005G031082P01LogY ^ 2))))) + ((q11EdgeS005G031082P01LogUp - q11EdgeS005G031082P01LogDown) / q11EdgeS005G031082P01LogDown)) + ((q11EdgeS005G031082P01LogK : Rat) * L2.lo))) = q11EdgeS005G031082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G031082P01LogValue : QI := ⟨((-32533092085 : Rat) / 34359738368), ((-260264736677 : Rat) / 274877906944)⟩
theorem q11EdgeS005G031082P01LogValue_exact : logI q11EdgeS005G031082P01LogArgument = q11EdgeS005G031082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082P01LogArgument q11EdgeS005G031082P01LogK q11EdgeS005G031082P01LogPositive q11EdgeS005G031082P01LogValue q11EdgeS005G031082P01LogK_exact q11EdgeS005G031082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P01LogArgument = N3.frac (20108418984065474356625028783554792242049) (51830365214511785395607469671202006250000) := by simp only [q11EdgeS005G031082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830365214511785395607469671202006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830365214511785395607469671202006250000 < (20108418984065474356625028783554792242049 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P01LogPositive.lo = N3.frac (-32533092085) (34359738368) := by simp only [q11EdgeS005G031082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082P01LogPositive.hi = N3.frac (-260264736677) (274877906944) := by simp only [q11EdgeS005G031082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082P01LogValue.lo = N3.frac (-32533092085) (34359738368) := by simp only [q11EdgeS005G031082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082P01LogValue.hi = N3.frac (-260264736677) (274877906944) := by simp only [q11EdgeS005G031082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-32533092085 : Int) * 34359738368 = (-32533092085 : Int) * 34359738368 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P01LogPositive.lo = q11EdgeS005G031082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-260264736677 : Int) * 274877906944 = (-260264736677 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082P01LogPositive.hi = q11EdgeS005G031082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082P01AtanMagnitude : Rat := ((94601722653174584257 : Rat) / 105635851182812500000)
def q11EdgeS005G031082P01AtanReduced : Rat := ((94601722653174584257 : Rat) / 105635851182812500000)
def q11EdgeS005G031082P01AtanRatio : Rat := ((61499337064260837028 : Rat) / 706348572690773752771)
def q11EdgeS005G031082P01AtanDown : Rat := ((95730689941 : Rat) / 1099511627776)
def q11EdgeS005G031082P01AtanUp : Rat := ((47865344971 : Rat) / 549755813888)
def q11EdgeS005G031082P01AtanIndex : Nat := 3
theorem q11EdgeS005G031082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082P01AtanArgument = q11EdgeS005G031082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082P01AtanArgument = N3.frac (-94601722653174584257) (105635851182812500000) := by simp only [q11EdgeS005G031082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (105635851182812500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-94601722653174584257 : Int) * 1 < (0 : Int) * 105635851182812500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G031082P01AtanArgument) = N3.frac (94601722653174584257) (105635851182812500000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-94601722653174584257) (105635851182812500000))
  have hBridge8 : q11EdgeS005G031082P01AtanMagnitude = N3.frac (94601722653174584257) (105635851182812500000) := by simp only [q11EdgeS005G031082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (94601722653174584257 : Int) * 105635851182812500000 = (94601722653174584257 : Int) * 105635851182812500000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G031082P01AtanArgument) = q11EdgeS005G031082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G031082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082P01AtanMagnitude = q11EdgeS005G031082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G031082P01AtanMagnitude = N3.frac (94601722653174584257) (105635851182812500000) := by simp only [q11EdgeS005G031082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (105635851182812500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (94601722653174584257 : Int) * 1 ≤ (1 : Int) * 105635851182812500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G031082P01AtanReduced = N3.frac (94601722653174584257) (105635851182812500000) := by simp only [q11EdgeS005G031082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (94601722653174584257 : Int) * 105635851182812500000 = (94601722653174584257 : Int) * 105635851182812500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082P01AtanMagnitude = q11EdgeS005G031082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G031082P01AtanIndex_exact : atIdx q11EdgeS005G031082P01AtanReduced = q11EdgeS005G031082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G031082P01AtanReduced = N3.frac (94601722653174584257) (105635851182812500000) := by simp only [q11EdgeS005G031082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (105635851182812500000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 105635851182812500000 ≤ (94601722653174584257 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (105635851182812500000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 105635851182812500000 ≤ (94601722653174584257 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (105635851182812500000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 105635851182812500000 ≤ (94601722653174584257 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G031082P01AtanIndex]
theorem q11EdgeS005G031082P01AtanRatio_exact : (q11EdgeS005G031082P01AtanReduced - (q11EdgeS005G031082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082P01AtanReduced * ((q11EdgeS005G031082P01AtanIndex : Rat) / 4)) = q11EdgeS005G031082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G031082P01AtanReduced = N3.frac (94601722653174584257) (105635851182812500000) := by simp only [q11EdgeS005G031082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G031082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G031082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G031082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((94601722653174584257 : Int) * 4 - (3 : Int) * 105635851182812500000) * (105635851182812500000 : Int) = (15374834266065209257 : Int) * 105635851182812500000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P01AtanReduced - ((q11EdgeS005G031082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (15374834266065209257) (105635851182812500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (422543404731250000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (94601722653174584257 : Int) * (3 : Int) * (422543404731250000000 : Int) = (283805167959523752771 : Int) * 105635851182812500000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P01AtanReduced * ((q11EdgeS005G031082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (283805167959523752771) (422543404731250000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (422543404731250000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (422543404731250000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 422543404731250000000 + (283805167959523752771 : Int) * 1) * (422543404731250000000 : Int) = (706348572690773752771 : Int) * 1 * 422543404731250000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082P01AtanReduced * ((q11EdgeS005G031082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (706348572690773752771) (422543404731250000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (422543404731250000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (706348572690773752771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (706348572690773752771 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (15374834266065209257 : Int) * 422543404731250000000 * (706348572690773752771 : Int) = (61499337064260837028 : Int) * 105635851182812500000 * (706348572690773752771 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082P01AtanReduced - ((q11EdgeS005G031082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P01AtanReduced * ((q11EdgeS005G031082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (61499337064260837028) (706348572690773752771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082P01AtanRatio = N3.frac (61499337064260837028) (706348572690773752771) := by simp only [q11EdgeS005G031082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (706348572690773752771 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (706348572690773752771 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (61499337064260837028 : Int) * 706348572690773752771 = (61499337064260837028 : Int) * 706348572690773752771 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082P01AtanReduced - ((q11EdgeS005G031082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P01AtanReduced * ((q11EdgeS005G031082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082P01AtanDown_exact : rdn q11EdgeS005G031082P01AtanRatio = q11EdgeS005G031082P01AtanDown := by
  have hBridge1 : q11EdgeS005G031082P01AtanRatio = N3.frac (61499337064260837028) (706348572690773752771) := by simp only [q11EdgeS005G031082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (706348572690773752771 : Nat) := by decide +kernel
  have hInt3 : (95730689941 : Int) * 706348572690773752771 ≤ (61499337064260837028 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (61499337064260837028 : Int) * 1099511627776 < ((95730689941 : Int)+1) * 706348572690773752771 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082P01AtanRatio) = N3.frac (95730689941) 1099511627776 := root129_rdn_cert (95730689941 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (95730689941 : Int) * 1099511627776 = (95730689941 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082P01AtanRatio) = q11EdgeS005G031082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082P01AtanUp_exact : rup q11EdgeS005G031082P01AtanRatio = q11EdgeS005G031082P01AtanUp := by
  have hBridge1 : q11EdgeS005G031082P01AtanRatio = N3.frac (61499337064260837028) (706348572690773752771) := by simp only [q11EdgeS005G031082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (706348572690773752771 : Nat) := by decide +kernel
  have hInt3 : ((95730689942 : Int)-1) * 706348572690773752771 < (61499337064260837028 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (61499337064260837028 : Int) * 1099511627776 ≤ (95730689942 : Int) * 706348572690773752771 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082P01AtanRatio) = N3.frac (95730689942) 1099511627776 := root129_rup_cert (95730689942 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P01AtanUp = N3.frac (47865344971) (549755813888) := by simp only [q11EdgeS005G031082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (95730689942 : Int) * 549755813888 = (47865344971 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082P01AtanRatio) = q11EdgeS005G031082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082P01AtanH0 : Rat := ((8924989023697032335328463505817104187053945619309455939250347572560994333841641978600395021494263064827054392501665721315133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G031082P01AtanH1 : Rat := ((2455904351529584308229207717275345329984324432837890227112285930885159465333371915393734345069581147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G031082P01AtanH2 : Rat := ((1217833964844479346029016096474241223625272928280867738514023679200619868493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G031082P01AtanH3 : Rat := ((143840867302879370832028145201296670332774549171855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G031082P01AtanH4 : Rat := ((13215704730791702014516607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G031082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P01AtanP1 : Rat := ((9164364996579878583481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G031082P01AtanP2 : Rat := ((83985585790538518001102939633731931086077361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G031082P01AtanP3 : Rat := ((769674562636067624880063146762722562323205155260328805977462673641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G031082P01AtanP4 : Rat := ((7053578620579905423662470504097480457876808733649481522878450635016663411237494076724321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G031082P01AtanP5 : Rat := ((64641569011066669664576636318479767054937269413099078939085476927317520690632291475229065156754743194021541401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G031082P01AtanP6 : Rat := ((592398932369021985568467833454445138404428866888402537803777723126177009440928509394055207811259363587359044187566336371412076196881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G031082P01AtanH6_exact : hsum (-q11EdgeS005G031082P01AtanDown ^ 2) 6 0 = q11EdgeS005G031082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge8 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (-9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082P01AtanH5_exact : hsum (-q11EdgeS005G031082P01AtanDown ^ 2) 5 1 = q11EdgeS005G031082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge8 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (-9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-9164364996579878583481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH6)) = q11EdgeS005G031082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P01AtanDown ^ 2) 5 0 q11EdgeS005G031082P01AtanH6 q11EdgeS005G031082P01AtanH5 q11EdgeS005G031082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9162704285af9151 : q11EdgeS005G031082P01AtanH4 = N3.frac (13215704730791702014516607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanH4_exact : hsum (-q11EdgeS005G031082P01AtanDown ^ 2) 4 2 = q11EdgeS005G031082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge8 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (-9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P01AtanH4 = N3.frac (13215704730791702014516607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9162704285af9151
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9164364996579878583481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9164364996579878583481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH5) = N3.frac (-9164364996579878583481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9164364996579878583481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13215704730791702014516607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH5)) = N3.frac (13215704730791702014516607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13215704730791702014516607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13215704730791702014516607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH5)) = q11EdgeS005G031082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P01AtanDown ^ 2) 4 1 q11EdgeS005G031082P01AtanH5 q11EdgeS005G031082P01AtanH4 q11EdgeS005G031082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f6603924881282f0 : q11EdgeS005G031082P01AtanH3 = N3.frac (143840867302879370832028145201296670332774549171855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanH3_exact : hsum (-q11EdgeS005G031082P01AtanDown ^ 2) 3 3 = q11EdgeS005G031082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge8 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (-9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P01AtanH3 = N3.frac (143840867302879370832028145201296670332774549171855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f6603924881282f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P01AtanH4 = N3.frac (13215704730791702014516607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9162704285af9151
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9164364996579878583481 : Int) * (13215704730791702014516607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-121113541840002581448093319659335516166110368967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH4) = N3.frac (-121113541840002581448093319659335516166110368967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-121113541840002581448093319659335516166110368967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143840867302879370832028145201296670332774549171855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH4)) = N3.frac (143840867302879370832028145201296670332774549171855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143840867302879370832028145201296670332774549171855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143840867302879370832028145201296670332774549171855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH4)) = q11EdgeS005G031082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P01AtanDown ^ 2) 3 2 q11EdgeS005G031082P01AtanH4 q11EdgeS005G031082P01AtanH3 q11EdgeS005G031082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_da27a887cca6ec47 : q11EdgeS005G031082P01AtanH2 = N3.frac (1217833964844479346029016096474241223625272928280867738514023679200619868493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanH2_exact : hsum (-q11EdgeS005G031082P01AtanDown ^ 2) 2 4 = q11EdgeS005G031082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge8 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (-9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P01AtanH2 = N3.frac (1217833964844479346029016096474241223625272928280867738514023679200619868493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da27a887cca6ec47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P01AtanH3 = N3.frac (143840867302879370832028145201296670332774549171855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f6603924881282f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9164364996579878583481 : Int) * (143840867302879370832028145201296670332774549171855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1318210209388198874441814308120261568634682450787239892849883659033127255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH3) = N3.frac (-1318210209388198874441814308120261568634682450787239892849883659033127255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1318210209388198874441814308120261568634682450787239892849883659033127255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217833964844479346029016096474241223625272928280867738514023679200619868493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH3)) = N3.frac (1217833964844479346029016096474241223625272928280867738514023679200619868493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217833964844479346029016096474241223625272928280867738514023679200619868493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217833964844479346029016096474241223625272928280867738514023679200619868493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH3)) = q11EdgeS005G031082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P01AtanDown ^ 2) 2 3 q11EdgeS005G031082P01AtanH3 q11EdgeS005G031082P01AtanH2 q11EdgeS005G031082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_60d1d577cdde0560 : q11EdgeS005G031082P01AtanH1 = N3.frac (2455904351529584308229207717275345329984324432837890227112285930885159465333371915393734345069581147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanH1_exact : hsum (-q11EdgeS005G031082P01AtanDown ^ 2) 1 5 = q11EdgeS005G031082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge8 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (-9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P01AtanH1 = N3.frac (2455904351529584308229207717275345329984324432837890227112285930885159465333371915393734345069581147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60d1d577cdde0560
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P01AtanH2 = N3.frac (1217833964844479346029016096474241223625272928280867738514023679200619868493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da27a887cca6ec47
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9164364996579878583481 : Int) * (1217833964844479346029016096474241223625272928280867738514023679200619868493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11160674959066836937042353350487362381799290484043722176547126149504317943267919882786865342164133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH2) = N3.frac (-11160674959066836937042353350487362381799290484043722176547126149504317943267919882786865342164133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11160674959066836937042353350487362381799290484043722176547126149504317943267919882786865342164133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455904351529584308229207717275345329984324432837890227112285930885159465333371915393734345069581147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH2)) = N3.frac (2455904351529584308229207717275345329984324432837890227112285930885159465333371915393734345069581147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455904351529584308229207717275345329984324432837890227112285930885159465333371915393734345069581147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455904351529584308229207717275345329984324432837890227112285930885159465333371915393734345069581147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH2)) = q11EdgeS005G031082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P01AtanDown ^ 2) 1 4 q11EdgeS005G031082P01AtanH2 q11EdgeS005G031082P01AtanH1 q11EdgeS005G031082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5ed045e1c55a2f0f : q11EdgeS005G031082P01AtanH0 = N3.frac (8924989023697032335328463505817104187053945619309455939250347572560994333841641978600395021494263064827054392501665721315133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanH0_exact : hsum (-q11EdgeS005G031082P01AtanDown ^ 2) 0 6 = q11EdgeS005G031082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge8 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (-9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P01AtanH0 = N3.frac (8924989023697032335328463505817104187053945619309455939250347572560994333841641978600395021494263064827054392501665721315133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ed045e1c55a2f0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P01AtanH1 = N3.frac (2455904351529584308229207717275345329984324432837890227112285930885159465333371915393734345069581147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60d1d577cdde0560
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9164364996579878583481 : Int) * (2455904351529584308229207717275345329984324432837890227112285930885159465333371915393734345069581147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-22506803874105927829296425173331957498484952843803532707887097852349676446712760791326127621414521098350098383904343232707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH1) = N3.frac (-22506803874105927829296425173331957498484952843803532707887097852349676446712760791326127621414521098350098383904343232707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-22506803874105927829296425173331957498484952843803532707887097852349676446712760791326127621414521098350098383904343232707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8924989023697032335328463505817104187053945619309455939250347572560994333841641978600395021494263064827054392501665721315133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH1)) = N3.frac (8924989023697032335328463505817104187053945619309455939250347572560994333841641978600395021494263064827054392501665721315133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8924989023697032335328463505817104187053945619309455939250347572560994333841641978600395021494263064827054392501665721315133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8924989023697032335328463505817104187053945619309455939250347572560994333841641978600395021494263064827054392501665721315133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P01AtanDown ^ 2)) * q11EdgeS005G031082P01AtanH1)) = q11EdgeS005G031082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P01AtanDown ^ 2) 0 5 q11EdgeS005G031082P01AtanH1 q11EdgeS005G031082P01AtanH0 q11EdgeS005G031082P01AtanH1_exact hBridge33
theorem q11EdgeS005G031082P01AtanP0_exact : (q11EdgeS005G031082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G031082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d6ba5ffaa4bb34e : q11EdgeS005G031082P01AtanP1 = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanP1_exact : (q11EdgeS005G031082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G031082P01AtanP1 = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d6ba5ffaa4bb34e
  have hBridge2 : q11EdgeS005G031082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge10 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9164364996579878583481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P01AtanP0 * (q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9164364996579878583481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9164364996579878583481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P01AtanP0 * (q11EdgeS005G031082P01AtanDown ^ 2)) = q11EdgeS005G031082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P01AtanDown ^ 2) 0 q11EdgeS005G031082P01AtanP0 q11EdgeS005G031082P01AtanP1 q11EdgeS005G031082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fb4942f416038f9c : q11EdgeS005G031082P01AtanP2 = N3.frac (83985585790538518001102939633731931086077361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanP2_exact : (q11EdgeS005G031082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G031082P01AtanP2 = N3.frac (83985585790538518001102939633731931086077361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb4942f416038f9c
  have hBridge2 : q11EdgeS005G031082P01AtanP1 = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d6ba5ffaa4bb34e
  have hBridge3 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge10 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9164364996579878583481 : Int) * (9164364996579878583481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (83985585790538518001102939633731931086077361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P01AtanP1 * (q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (83985585790538518001102939633731931086077361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83985585790538518001102939633731931086077361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (83985585790538518001102939633731931086077361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P01AtanP1 * (q11EdgeS005G031082P01AtanDown ^ 2)) = q11EdgeS005G031082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P01AtanDown ^ 2) 1 q11EdgeS005G031082P01AtanP1 q11EdgeS005G031082P01AtanP2 q11EdgeS005G031082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ca787141c3d95f6f : q11EdgeS005G031082P01AtanP3 = N3.frac (769674562636067624880063146762722562323205155260328805977462673641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanP3_exact : (q11EdgeS005G031082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G031082P01AtanP3 = N3.frac (769674562636067624880063146762722562323205155260328805977462673641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca787141c3d95f6f
  have hBridge2 : q11EdgeS005G031082P01AtanP2 = N3.frac (83985585790538518001102939633731931086077361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb4942f416038f9c
  have hBridge3 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge10 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83985585790538518001102939633731931086077361 : Int) * (9164364996579878583481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (769674562636067624880063146762722562323205155260328805977462673641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P01AtanP2 * (q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (769674562636067624880063146762722562323205155260328805977462673641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (769674562636067624880063146762722562323205155260328805977462673641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (769674562636067624880063146762722562323205155260328805977462673641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P01AtanP2 * (q11EdgeS005G031082P01AtanDown ^ 2)) = q11EdgeS005G031082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P01AtanDown ^ 2) 2 q11EdgeS005G031082P01AtanP2 q11EdgeS005G031082P01AtanP3 q11EdgeS005G031082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bcf6c4454ad53911 : q11EdgeS005G031082P01AtanP4 = N3.frac (7053578620579905423662470504097480457876808733649481522878450635016663411237494076724321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanP4_exact : (q11EdgeS005G031082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G031082P01AtanP4 = N3.frac (7053578620579905423662470504097480457876808733649481522878450635016663411237494076724321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bcf6c4454ad53911
  have hBridge2 : q11EdgeS005G031082P01AtanP3 = N3.frac (769674562636067624880063146762722562323205155260328805977462673641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca787141c3d95f6f
  have hBridge3 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge10 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (769674562636067624880063146762722562323205155260328805977462673641 : Int) * (9164364996579878583481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7053578620579905423662470504097480457876808733649481522878450635016663411237494076724321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P01AtanP3 * (q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (7053578620579905423662470504097480457876808733649481522878450635016663411237494076724321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7053578620579905423662470504097480457876808733649481522878450635016663411237494076724321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7053578620579905423662470504097480457876808733649481522878450635016663411237494076724321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P01AtanP3 * (q11EdgeS005G031082P01AtanDown ^ 2)) = q11EdgeS005G031082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P01AtanDown ^ 2) 3 q11EdgeS005G031082P01AtanP3 q11EdgeS005G031082P01AtanP4 q11EdgeS005G031082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a608d68f6ac0801a : q11EdgeS005G031082P01AtanP5 = N3.frac (64641569011066669664576636318479767054937269413099078939085476927317520690632291475229065156754743194021541401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanP5_exact : (q11EdgeS005G031082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G031082P01AtanP5 = N3.frac (64641569011066669664576636318479767054937269413099078939085476927317520690632291475229065156754743194021541401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a608d68f6ac0801a
  have hBridge2 : q11EdgeS005G031082P01AtanP4 = N3.frac (7053578620579905423662470504097480457876808733649481522878450635016663411237494076724321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bcf6c4454ad53911
  have hBridge3 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge10 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7053578620579905423662470504097480457876808733649481522878450635016663411237494076724321 : Int) * (9164364996579878583481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (64641569011066669664576636318479767054937269413099078939085476927317520690632291475229065156754743194021541401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P01AtanP4 * (q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (64641569011066669664576636318479767054937269413099078939085476927317520690632291475229065156754743194021541401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64641569011066669664576636318479767054937269413099078939085476927317520690632291475229065156754743194021541401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (64641569011066669664576636318479767054937269413099078939085476927317520690632291475229065156754743194021541401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P01AtanP4 * (q11EdgeS005G031082P01AtanDown ^ 2)) = q11EdgeS005G031082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P01AtanDown ^ 2) 4 q11EdgeS005G031082P01AtanP4 q11EdgeS005G031082P01AtanP5 q11EdgeS005G031082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fdee1de0e1e645f6 : q11EdgeS005G031082P01AtanP6 = N3.frac (592398932369021985568467833454445138404428866888402537803777723126177009440928509394055207811259363587359044187566336371412076196881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanP6_exact : (q11EdgeS005G031082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G031082P01AtanP6 = N3.frac (592398932369021985568467833454445138404428866888402537803777723126177009440928509394055207811259363587359044187566336371412076196881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fdee1de0e1e645f6
  have hBridge2 : q11EdgeS005G031082P01AtanP5 = N3.frac (64641569011066669664576636318479767054937269413099078939085476927317520690632291475229065156754743194021541401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a608d68f6ac0801a
  have hBridge3 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95730689941 : Int) * (95730689941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9164364996579878583481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P01AtanDown ^ 2) = (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanDown) := pow_two q11EdgeS005G031082P01AtanDown
  have hBridge10 : (q11EdgeS005G031082P01AtanDown ^ 2) = N3.frac (9164364996579878583481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64641569011066669664576636318479767054937269413099078939085476927317520690632291475229065156754743194021541401 : Int) * (9164364996579878583481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (592398932369021985568467833454445138404428866888402537803777723126177009440928509394055207811259363587359044187566336371412076196881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P01AtanP5 * (q11EdgeS005G031082P01AtanDown ^ 2)) = N3.frac (592398932369021985568467833454445138404428866888402537803777723126177009440928509394055207811259363587359044187566336371412076196881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (592398932369021985568467833454445138404428866888402537803777723126177009440928509394055207811259363587359044187566336371412076196881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (592398932369021985568467833454445138404428866888402537803777723126177009440928509394055207811259363587359044187566336371412076196881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P01AtanP5 * (q11EdgeS005G031082P01AtanDown ^ 2)) = q11EdgeS005G031082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P01AtanDown ^ 2) 5 q11EdgeS005G031082P01AtanP5 q11EdgeS005G031082P01AtanP6 q11EdgeS005G031082P01AtanP5_exact hBridge19
def q11EdgeS005G031082P01AtanSeries : QI := ⟨((13427707893352726615642118119662684318919790511581254519083688117120522098958924334445222170385522158189935648304070072352222443631860507652400984254659834077299 : Rat) / (45045 * 2 ^ 520)), ((13427707893493738784647617857752264865629404344259135151654460518130804190671084954146183014791074837364301822965257775631680507836364130573019959568953834020749 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G031082P01AtanShifted : QI := ⟨((10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G031082P01AtanPositive : QI := ⟨((10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G031082P01AtanValue : QI := ⟨((-803026837651 : Rat) / 1099511627776), ((-803026837649 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c95e2e8650382906 : q11EdgeS005G031082P01AtanSeries.lo = N3.frac (13427707893352726615642118119662684318919790511581254519083688117120522098958924334445222170385522158189935648304070072352222443631860507652400984254659834077299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3375fc3603111000 : q11EdgeS005G031082P01AtanSeries.hi = N3.frac (13427707893493738784647617857752264865629404344259135151654460518130804190671084954146183014791074837364301822965257775631680507836364130573019959568953834020749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanSeries_exact : atser q11EdgeS005G031082P01AtanRatio = q11EdgeS005G031082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082P01AtanRatio q11EdgeS005G031082P01AtanDown q11EdgeS005G031082P01AtanUp q11EdgeS005G031082P01AtanH0 q11EdgeS005G031082P01AtanP6 q11EdgeS005G031082P01AtanSeries
    q11EdgeS005G031082P01AtanDown_exact q11EdgeS005G031082P01AtanUp_exact q11EdgeS005G031082P01AtanH0_exact q11EdgeS005G031082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P01AtanDown = N3.frac (95730689941) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P01AtanUp = N3.frac (47865344971) (549755813888) := by simp only [q11EdgeS005G031082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P01AtanH0 = N3.frac (8924989023697032335328463505817104187053945619309455939250347572560994333841641978600395021494263064827054392501665721315133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ed045e1c55a2f0f
  have hBridge7 : q11EdgeS005G031082P01AtanP6 = N3.frac (592398932369021985568467833454445138404428866888402537803777723126177009440928509394055207811259363587359044187566336371412076196881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fdee1de0e1e645f6
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (95730689941 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G031082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (95730689941 : Int) * (8924989023697032335328463505817104187053945619309455939250347572560994333841641978600395021494263064827054392501665721315133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (854395356954368904015180280267311050785354134322788749049775955445318547883652071647724172942787327969247126836919076493247111974177153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanH0) = N3.frac (854395356954368904015180280267311050785354134322788749049775955445318547883652071647724172942787327969247126836919076493247111974177153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (95730689941 : Int) * (592398932369021985568467833454445138404428866888402537803777723126177009440928509394055207811259363587359044187566336371412076196881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (56710758515998272293867170790859514492789211317283624795290976311074996511472156887949604887615991384314454126162031194540960482746681482274021 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanP6) = N3.frac (56710758515998272293867170790859514492789211317283624795290976311074996511472156887949604887615991384314454126162031194540960482746681482274021) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (56710758515998272293867170790859514492789211317283624795290976311074996511472156887949604887615991384314454126162031194540960482746681482274021 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (56710758515998272293867170790859514492789211317283624795290976311074996511472156887949604887615991384314454126162031194540960482746681482274021 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanP6) / (13 : Rat)) = N3.frac (56710758515998272293867170790859514492789211317283624795290976311074996511472156887949604887615991384314454126162031194540960482746681482274021) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((854395356954368904015180280267311050785354134322788749049775955445318547883652071647724172942787327969247126836919076493247111974177153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (56710758515998272293867170790859514492789211317283624795290976311074996511472156887949604887615991384314454126162031194540960482746681482274021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13427707893352726615642118119662684318919790511581254519083688117120522098958924334445222170385522158189935648304070072352222443631860507652400984254659834077299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanH0) - ((q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanP6) / (13 : Rat))) = N3.frac (13427707893352726615642118119662684318919790511581254519083688117120522098958924334445222170385522158189935648304070072352222443631860507652400984254659834077299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((854395356954368904015180280267311050785354134322788749049775955445318547883652071647724172942787327969247126836919076493247111974177153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (56710758515998272293867170790859514492789211317283624795290976311074996511472156887949604887615991384314454126162031194540960482746681482274021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13427707893353119621198633987689680818413371168016689548318116892640353465424760084171046672432755648951806827124363371519316746508038676508546418757331993042829 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanH0) + ((q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanP6) / (13 : Rat))) = N3.frac (13427707893353119621198633987689680818413371168016689548318116892640353465424760084171046672432755648951806827124363371519316746508038676508546418757331993042829) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((47865344971 : Int) * 1099511627776 - (95730689941 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082P01AtanUp - q11EdgeS005G031082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13427707893353119621198633987689680818413371168016689548318116892640353465424760084171046672432755648951806827124363371519316746508038676508546418757331993042829 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13427707893493738784647617857752264865629404344259135151654460518130804190671084954146183014791074837364301822965257775631680507836364130573019959568953834020749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanH0) + ((q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P01AtanUp - q11EdgeS005G031082P01AtanDown)) = N3.frac (13427707893493738784647617857752264865629404344259135151654460518130804190671084954146183014791074837364301822965257775631680507836364130573019959568953834020749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G031082P01AtanSeries.lo = N3.frac (13427707893352726615642118119662684318919790511581254519083688117120522098958924334445222170385522158189935648304070072352222443631860507652400984254659834077299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c95e2e8650382906
  have hBridge52 : q11EdgeS005G031082P01AtanSeries.hi = N3.frac (13427707893493738784647617857752264865629404344259135151654460518130804190671084954146183014791074837364301822965257775631680507836364130573019959568953834020749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3375fc3603111000
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13427707893352726615642118119662684318919790511581254519083688117120522098958924334445222170385522158189935648304070072352222443631860507652400984254659834077299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13427707893352726615642118119662684318919790511581254519083688117120522098958924334445222170385522158189935648304070072352222443631860507652400984254659834077299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanH0) - ((q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanP6) / (13 : Rat))) = q11EdgeS005G031082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13427707893493738784647617857752264865629404344259135151654460518130804190671084954146183014791074837364301822965257775631680507836364130573019959568953834020749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13427707893493738784647617857752264865629404344259135151654460518130804190671084954146183014791074837364301822965257775631680507836364130573019959568953834020749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanH0) + ((q11EdgeS005G031082P01AtanDown * q11EdgeS005G031082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P01AtanUp - q11EdgeS005G031082P01AtanDown)) = q11EdgeS005G031082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d1f667bf3a3bcf0d : q11EdgeS005G031082P01AtanShifted.lo = N3.frac (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1294dfb0659f480c : q11EdgeS005G031082P01AtanShifted.hi = N3.frac (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanShifted_exact : atanS q11EdgeS005G031082P01AtanReduced = q11EdgeS005G031082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082P01AtanReduced q11EdgeS005G031082P01AtanRatio q11EdgeS005G031082P01AtanIndex q11EdgeS005G031082P01AtanSeries q11EdgeS005G031082P01AtanShifted
    q11EdgeS005G031082P01AtanIndex_exact q11EdgeS005G031082P01AtanRatio_exact q11EdgeS005G031082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P01AtanSeries.lo = N3.frac (13427707893352726615642118119662684318919790511581254519083688117120522098958924334445222170385522158189935648304070072352222443631860507652400984254659834077299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c95e2e8650382906
  have hBridge9 : q11EdgeS005G031082P01AtanSeries.hi = N3.frac (13427707893493738784647617857752264865629404344259135151654460518130804190671084954146183014791074837364301822965257775631680507836364130573019959568953834020749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3375fc3603111000
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13427707893352726615642118119662684318919790511581254519083688117120522098958924334445222170385522158189935648304070072352222443631860507652400984254659834077299 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G031082P01AtanSeries.lo) = N3.frac (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13427707893493738784647617857752264865629404344259135151654460518130804190671084954146183014791074837364301822965257775631680507836364130573019959568953834020749 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G031082P01AtanSeries.hi) = N3.frac (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082P01AtanShifted.lo = N3.frac (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1f667bf3a3bcf0d
  have hBridge21 : q11EdgeS005G031082P01AtanShifted.hi = N3.frac (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1294dfb0659f480c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G031082P01AtanSeries.lo) = q11EdgeS005G031082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G031082P01AtanSeries.hi) = q11EdgeS005G031082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cd3eaa7e3a8057cb : q11EdgeS005G031082P01AtanPositive.lo = N3.frac (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2079e23747f9d7ec : q11EdgeS005G031082P01AtanPositive.hi = N3.frac (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P01AtanPositive_exact : atanP q11EdgeS005G031082P01AtanMagnitude = q11EdgeS005G031082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082P01AtanMagnitude q11EdgeS005G031082P01AtanReduced q11EdgeS005G031082P01AtanShifted q11EdgeS005G031082P01AtanPositive
    q11EdgeS005G031082P01AtanReduced_exact q11EdgeS005G031082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P01AtanMagnitude = N3.frac (94601722653174584257) (105635851182812500000) := by simp only [q11EdgeS005G031082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (105635851182812500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (94601722653174584257 : Int) * 1 ≤ (1 : Int) * 105635851182812500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P01AtanShifted.lo = N3.frac (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1f667bf3a3bcf0d
  have hBridge10 : q11EdgeS005G031082P01AtanShifted.hi = N3.frac (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1294dfb0659f480c
  have hBridge11 : q11EdgeS005G031082P01AtanPositive.lo = N3.frac (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd3eaa7e3a8057cb
  have hBridge12 : q11EdgeS005G031082P01AtanPositive.hi = N3.frac (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2079e23747f9d7ec
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G031082P01AtanShifted.lo = q11EdgeS005G031082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G031082P01AtanShifted.hi = q11EdgeS005G031082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G031082P01AtanValue_exact : atanI q11EdgeS005G031082P01AtanArgument = q11EdgeS005G031082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082P01AtanArgument q11EdgeS005G031082P01AtanMagnitude q11EdgeS005G031082P01AtanPositive q11EdgeS005G031082P01AtanValue
    q11EdgeS005G031082P01AtanMagnitude_exact q11EdgeS005G031082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P01AtanArgument = N3.frac (-94601722653174584257) (105635851182812500000) := by simp only [q11EdgeS005G031082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (105635851182812500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-94601722653174584257 : Int) * 1 < (0 : Int) * 105635851182812500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P01AtanPositive.lo = N3.frac (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd3eaa7e3a8057cb
  have hBridge10 : q11EdgeS005G031082P01AtanPositive.hi = N3.frac (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2079e23747f9d7ec
  have hBridge11 : (-q11EdgeS005G031082P01AtanPositive.hi) = N3.frac (-10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-803026837651 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14523126867734718952687149071166041969679639087757011424904972499135254712989706623067058878030987235975063795367675243780059085487271455678893857419463628942454905480281063424 rfl
  have hInt14 : (-10768982137434778224447982538673902331772098644112828180666509718032189477623243647049640470743106583580326238564566378481839322613520636788711718332777208445178356999401826301 : Int) * 1099511627776 < ((-803026837651 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 221861125533452100787263918193878411480225008643973919322513468453779972915149909404631252851048039911105273284919096080960046623669297329824495106880563057545094519718936575 rfl
  have hBridge15 : (rdn (-q11EdgeS005G031082P01AtanPositive.hi)) = N3.frac (-803026837651) 1099511627776 := root129_rdn_cert (-803026837651 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G031082P01AtanPositive.lo) = N3.frac (-10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-803026837649 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14564336503389922985930599701560181576221115435831890732366028770505156204904339834642823048424665572685831534936637810608154941803420276143869291722733242248220609948644540415 rfl
  have hInt19 : (-10768982137421330256045109295018709746397715319163068572273153084125085015209909046318699915098725404952520860206871245893077590476048650919708417161568100278129073156152825859 : Int) * 1099511627776 ≤ (-803026837649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180651489878248067543813287799738804938748660569094611861457197083878481000516697828867082457369703200337533715956529252864190307520476864849060803610949751779390051355459584 rfl
  have hBridge20 : (rup (-q11EdgeS005G031082P01AtanPositive.lo)) = N3.frac (-803026837649) 1099511627776 := root129_rup_cert (-803026837649 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P01AtanValue.lo = N3.frac (-803026837651) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G031082P01AtanValue.hi = N3.frac (-803026837649) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-803026837651 : Int) * 1099511627776 = (-803026837651 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G031082P01AtanPositive.hi)) = q11EdgeS005G031082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-803026837649 : Int) * 1099511627776 = (-803026837649 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G031082P01AtanPositive.lo)) = q11EdgeS005G031082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G031082P01 : EV := ⟨⟨((300577194459 : Rat) / 1099511627776), ((9393037327 : Rat) / 34359738368)⟩, ⟨((-32533092085 : Rat) / 68719476736), ((-260264736677 : Rat) / 549755813888)⟩, ⟨((-803026837651 : Rat) / 1099511627776), ((-803026837649 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G031082P01AtU_exact : edge q11EdgeS005G031082P01U q11EdgeS005G031082Y = q11EdgeS005G031082P01 := by
  refine q11Edge082_exact q11EdgeS005G031082P01U q11EdgeS005G031082Y q11EdgeS005G031082P01LogArgument q11EdgeS005G031082P01AtanArgument q11EdgeS005G031082P01LogValue q11EdgeS005G031082P01AtanValue q11EdgeS005G031082P01
    q11EdgeS005G031082P01LogArgument_exact q11EdgeS005G031082P01AtanArgument_exact q11EdgeS005G031082P01LogValue_exact q11EdgeS005G031082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P01U = N3.frac (-94601722653174584257) (227662832308024722500) := by simp only [q11EdgeS005G031082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (227662832308024722500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-94601722653174584257 : Int) * 1 < (0 : Int) * 227662832308024722500 := by decide +kernel
  have hBridge19 : q11EdgeS005G031082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082P01LogValue.lo = N3.frac (-32533092085) (34359738368) := by simp only [q11EdgeS005G031082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082P01LogValue.hi = N3.frac (-260264736677) (274877906944) := by simp only [q11EdgeS005G031082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-32533092085 : Int) * (68719476736 : Int) = (-32533092085 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.lo) = N3.frac (-32533092085) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-260264736677 : Int) * (549755813888 : Int) = (-260264736677 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.hi) = N3.frac (-260264736677) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082P01AtanValue.lo = N3.frac (-803026837651) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082P01AtanValue.hi = N3.frac (-803026837649) (1099511627776) := by simp only [q11EdgeS005G031082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-260264736677 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-810020550565 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.hi) - (1 : Rat)) = N3.frac (-810020550565) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25031793133509078566322569216000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-94601722653174584257 : Int) * (-810020550565 : Int) * (25031793133509078566322569216000 : Int) = (15325867893584381856984024291041 : Int) * 227662832308024722500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.hi) - (1 : Rat))) = N3.frac (15325867893584381856984024291041) (25031793133509078566322569216000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (-803026837651 : Int) * (12515896566754539283161284608 : Int) = (-4241421175895278487953671875 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082P01AtanValue.lo) = N3.frac (-4241421175895278487953671875) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25031793133509078566322569216000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25031793133509078566322569216000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((15325867893584381856984024291041 : Int) * 12515896566754539283161284608 + (-4241421175895278487953671875 : Int) * 25031793133509078566322569216000) * (25031793133509078566322569216000 : Int) = (6843025541793824881076680541041 : Int) * 25031793133509078566322569216000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P01AtanValue.lo)) = N3.frac (6843025541793824881076680541041) (25031793133509078566322569216000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-32533092085 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-101252568821 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.lo) - (1 : Rat)) = N3.frac (-101252568821) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (15644870708443174103951605760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-94601722653174584257 : Int) * (-101252568821 : Int) * (15644870708443174103951605760000 : Int) = (9578667433525714306609955650997 : Int) * 227662832308024722500 * 68719476736 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.lo) - (1 : Rat))) = N3.frac (9578667433525714306609955650997) (15644870708443174103951605760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (-803026837649 : Int) * (12515896566754539283161284608 : Int) = (-4241421175884714902835390625 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082P01AtanValue.hi) = N3.frac (-4241421175884714902835390625) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15644870708443174103951605760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (15644870708443174103951605760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((9578667433525714306609955650997 : Int) * 12515896566754539283161284608 + (-4241421175884714902835390625 : Int) * 15644870708443174103951605760000) * (15644870708443174103951605760000 : Int) = (4276890963669820678065717369747 : Int) * 15644870708443174103951605760000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P01AtanValue.hi)) = N3.frac (4276890963669820678065717369747) (15644870708443174103951605760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25031793133509078566322569216000 : Nat) := by decide +kernel
  have hInt79 : (300577194459 : Int) * 25031793133509078566322569216000 ≤ (6843025541793824881076680541041 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (6843025541793824881076680541041 : Int) * 1099511627776 < ((300577194459 : Int)+1) * 25031793133509078566322569216000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P01AtanValue.lo))) = N3.frac (300577194459) 1099511627776 := root129_rdn_cert (300577194459 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15644870708443174103951605760000 : Nat) := by decide +kernel
  have hInt83 : ((300577194464 : Int)-1) * 15644870708443174103951605760000 < (4276890963669820678065717369747 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4276890963669820678065717369747 : Int) * 1099511627776 ≤ (300577194464 : Int) * 15644870708443174103951605760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P01AtanValue.hi))) = N3.frac (300577194464) 1099511627776 := root129_rup_cert (300577194464 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082P01.g.lo = N3.frac (300577194459) (1099511627776) := by simp only [q11EdgeS005G031082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (300577194459 : Int) * 1099511627776 = (300577194459 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P01AtanValue.lo))) = q11EdgeS005G031082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082P01.g.hi = N3.frac (9393037327) (34359738368) := by simp only [q11EdgeS005G031082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (300577194464 : Int) * 34359738368 = (9393037327 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P01AtanValue.hi))) = q11EdgeS005G031082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082P01.l.lo = N3.frac (-32533092085) (68719476736) := by simp only [q11EdgeS005G031082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-32533092085 : Int) * 68719476736 = (-32533092085 : Int) * 68719476736 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.lo) = q11EdgeS005G031082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082P01.l.hi = N3.frac (-260264736677) (549755813888) := by simp only [q11EdgeS005G031082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-260264736677 : Int) * 549755813888 = (-260264736677 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P01LogValue.hi) = q11EdgeS005G031082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082P01.a.lo = N3.frac (-803026837651) (1099511627776) := by simp only [q11EdgeS005G031082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-803026837651 : Int) * 1099511627776 = (-803026837651 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082P01AtanValue.lo = q11EdgeS005G031082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082P01.a.hi = N3.frac (-803026837649) (1099511627776) := by simp only [q11EdgeS005G031082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-803026837649 : Int) * 1099511627776 = (-803026837649 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082P01AtanValue.hi = q11EdgeS005G031082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082P01_exact : edge (q11EdgeS005G031082X - pinnedEdge 1) q11EdgeS005G031082Y = q11EdgeS005G031082P01 := by
  rw [q11EdgeS005G031082P01U_exact]
  exact q11EdgeS005G031082P01AtU_exact

end Li2Lean.P0.Q11Data
end
