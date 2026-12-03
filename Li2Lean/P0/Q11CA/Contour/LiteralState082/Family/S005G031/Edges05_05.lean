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

def q11EdgeS005G031082P05U : Rat := ((-208433138807186945507 : Rat) / 227662832308024722500)
def q11EdgeS005G031082P05LogArgument : Rat := ((54603306408133369716164197085170587487049 : Rat) / 51830365214511785395607469671202006250000)
def q11EdgeS005G031082P05AtanArgument : Rat := ((-208433138807186945507 : Rat) / 105635851182812500000)
theorem q11EdgeS005G031082P05U_exact : q11EdgeS005G031082X - pinnedEdge 5 = q11EdgeS005G031082P05U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 32 - (28 : Int) * 455325664616049445000) * (227662832308024722500 : Int) = (-208433138807186945507 : Int) * 455325664616049445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X - pinnedEdge 5) = N3.frac (-208433138807186945507) (227662832308024722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082P05U = N3.frac (-208433138807186945507) (227662832308024722500) := by simp only [q11EdgeS005G031082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-208433138807186945507 : Int) * 227662832308024722500 = (-208433138807186945507 : Int) * 227662832308024722500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X - pinnedEdge 5) = q11EdgeS005G031082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082P05LogArgument_exact : q11EdgeS005G031082P05U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082P05LogArgument := by
  have hBridge1 : q11EdgeS005G031082P05U = N3.frac (-208433138807186945507) (227662832308024722500) := by simp only [q11EdgeS005G031082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208433138807186945507 : Int) * (-208433138807186945507 : Int) * (51830365214511785395607469671202006250000 : Int) = (43444373353016060660868786928920587487049 : Int) * 227662832308024722500 * 227662832308024722500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P05U * q11EdgeS005G031082P05U) = N3.frac (43444373353016060660868786928920587487049) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05U ^ 2) = (q11EdgeS005G031082P05U * q11EdgeS005G031082P05U) := pow_two q11EdgeS005G031082P05U
  have hBridge8 : (q11EdgeS005G031082P05U ^ 2) = N3.frac (43444373353016060660868786928920587487049) (51830365214511785395607469671202006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((43444373353016060660868786928920587487049 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 51830365214511785395607469671202006250000) * (51830365214511785395607469671202006250000 : Int) = (54603306408133369716164197085170587487049 : Int) * 51830365214511785395607469671202006250000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082P05U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (54603306408133369716164197085170587487049) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082P05LogArgument = N3.frac (54603306408133369716164197085170587487049) (51830365214511785395607469671202006250000) := by simp only [q11EdgeS005G031082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54603306408133369716164197085170587487049 : Int) * 51830365214511785395607469671202006250000 = (54603306408133369716164197085170587487049 : Int) * 51830365214511785395607469671202006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082P05U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082P05AtanArgument_exact : q11EdgeS005G031082P05U / q11EdgeS005G031082Y = q11EdgeS005G031082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G031082P05U = N3.frac (-208433138807186945507) (227662832308024722500) := by simp only [q11EdgeS005G031082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208433138807186945507 : Int) * 91065132923209889 * (105635851182812500000 : Int) = (-208433138807186945507 : Int) * 227662832308024722500 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P05U / q11EdgeS005G031082Y) = N3.frac (-208433138807186945507) (105635851182812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082P05AtanArgument = N3.frac (-208433138807186945507) (105635851182812500000) := by simp only [q11EdgeS005G031082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-208433138807186945507 : Int) * 105635851182812500000 = (-208433138807186945507 : Int) * 105635851182812500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P05U / q11EdgeS005G031082Y) = q11EdgeS005G031082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082P05LogK : Int := 0
def q11EdgeS005G031082P05LogDown : Rat := ((1158335853167 : Rat) / 1099511627776)
def q11EdgeS005G031082P05LogUp : Rat := ((72395990823 : Rat) / 68719476736)
def q11EdgeS005G031082P05LogY : Rat := ((58824225391 : Rat) / 2257847480943)
theorem q11EdgeS005G031082P05LogK_exact : logRed q11EdgeS005G031082P05LogArgument = q11EdgeS005G031082P05LogK := by
  have hBridge1 : q11EdgeS005G031082P05LogArgument = N3.frac (54603306408133369716164197085170587487049) (51830365214511785395607469671202006250000) := by simp only [q11EdgeS005G031082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830365214511785395607469671202006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-8484975904489747771988921992924907814551 : Int) * 54603306408133369716164197085170587487049 + (8938924841856266147708056333581185613377 : Int) * 51830365214511785395607469671202006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082P05LogArgument.num = (54603306408133369716164197085170587487049 : Int) ∧ q11EdgeS005G031082P05LogArgument.den = (51830365214511785395607469671202006250000 : Nat) := N3.canonical hInt2 (-8484975904489747771988921992924907814551) (8938924841856266147708056333581185613377) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 54603306408133369716164197085170587487049 := by decide +kernel
  have hInt6 : (54603306408133369716164197085170587487049 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 54603306408133369716164197085170587487049 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 51830365214511785395607469671202006250000 := by decide +kernel
  have hInt9 : (51830365214511785395607469671202006250000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 51830365214511785395607469671202006250000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54603306408133369716164197085170587487049 : Int) * 1 * (51830365214511785395607469671202006250000 : Int) = (54603306408133369716164197085170587487049 : Int) * 51830365214511785395607469671202006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P05LogArgument / pow2z (0 : Int)) = N3.frac (54603306408133369716164197085170587487049) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51830365214511785395607469671202006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (54603306408133369716164197085170587487049 : Int) * 3 ≤ (4 : Int) * 51830365214511785395607469671202006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G031082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (51830365214511785395607469671202006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 51830365214511785395607469671202006250000 ≤ (54603306408133369716164197085170587487049 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G031082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54603306408133369716164197085170587487049 : Int) - (Nat.log2 51830365214511785395607469671202006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G031082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G031082P05LogDown_exact : rdn (q11EdgeS005G031082P05LogArgument / pow2z q11EdgeS005G031082P05LogK) = q11EdgeS005G031082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G031082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G031082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P05LogArgument = N3.frac (54603306408133369716164197085170587487049) (51830365214511785395607469671202006250000) := by simp only [q11EdgeS005G031082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54603306408133369716164197085170587487049 : Int) * 1 * (51830365214511785395607469671202006250000 : Int) = (54603306408133369716164197085170587487049 : Int) * 51830365214511785395607469671202006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P05LogArgument / pow2z q11EdgeS005G031082P05LogK) = N3.frac (54603306408133369716164197085170587487049) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51830365214511785395607469671202006250000 : Nat) := by decide +kernel
  have hInt17 : (1158335853167 : Int) * 51830365214511785395607469671202006250000 ≤ (54603306408133369716164197085170587487049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (54603306408133369716164197085170587487049 : Int) * 1099511627776 < ((1158335853167 : Int)+1) * 51830365214511785395607469671202006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G031082P05LogArgument / pow2z q11EdgeS005G031082P05LogK)) = N3.frac (1158335853167) 1099511627776 := root129_rdn_cert (1158335853167 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082P05LogDown = N3.frac (1158335853167) (1099511627776) := by simp only [q11EdgeS005G031082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1158335853167 : Int) * 1099511627776 = (1158335853167 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G031082P05LogArgument / pow2z q11EdgeS005G031082P05LogK)) = q11EdgeS005G031082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082P05LogUp_exact : rup (q11EdgeS005G031082P05LogArgument / pow2z q11EdgeS005G031082P05LogK) = q11EdgeS005G031082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G031082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G031082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P05LogArgument = N3.frac (54603306408133369716164197085170587487049) (51830365214511785395607469671202006250000) := by simp only [q11EdgeS005G031082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54603306408133369716164197085170587487049 : Int) * 1 * (51830365214511785395607469671202006250000 : Int) = (54603306408133369716164197085170587487049 : Int) * 51830365214511785395607469671202006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P05LogArgument / pow2z q11EdgeS005G031082P05LogK) = N3.frac (54603306408133369716164197085170587487049) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51830365214511785395607469671202006250000 : Nat) := by decide +kernel
  have hInt17 : ((1158335853168 : Int)-1) * 51830365214511785395607469671202006250000 < (54603306408133369716164197085170587487049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (54603306408133369716164197085170587487049 : Int) * 1099511627776 ≤ (1158335853168 : Int) * 51830365214511785395607469671202006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G031082P05LogArgument / pow2z q11EdgeS005G031082P05LogK)) = N3.frac (1158335853168) 1099511627776 := root129_rup_cert (1158335853168 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082P05LogUp = N3.frac (72395990823) (68719476736) := by simp only [q11EdgeS005G031082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1158335853168 : Int) * 68719476736 = (72395990823 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G031082P05LogArgument / pow2z q11EdgeS005G031082P05LogK)) = q11EdgeS005G031082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082P05LogY_exact : logCoordinate q11EdgeS005G031082P05LogDown = q11EdgeS005G031082P05LogY := by
  have hBridge1 : q11EdgeS005G031082P05LogDown = N3.frac (1158335853167) (1099511627776) := by simp only [q11EdgeS005G031082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1158335853167 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (58824225391 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082P05LogDown - (1 : Rat)) = N3.frac (58824225391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1158335853167 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2257847480943 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P05LogDown + (1 : Rat)) = N3.frac (2257847480943) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (58824225391 : Int) * 1099511627776 * (2257847480943 : Int) = (58824225391 : Int) * 1099511627776 * (2257847480943 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082P05LogDown - (1 : Rat)) / (q11EdgeS005G031082P05LogDown + (1 : Rat))) = N3.frac (58824225391) (2257847480943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082P05LogDown = ((q11EdgeS005G031082P05LogDown - (1 : Rat)) / (q11EdgeS005G031082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082P05LogDown = N3.frac (58824225391) (2257847480943) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58824225391 : Int) * 2257847480943 = (58824225391 : Int) * 2257847480943 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082P05LogDown = q11EdgeS005G031082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082P05LogH0 : Rat := ((1325882497389025548304734148457473370575282616881156911575192798697407815497661588534385591032084839801957005790441916101224588 : Rat) / 1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865)
def q11EdgeS005G031082P05LogH1 : Rat := ((86710803395549749130816028281579607722411984705742311119590896963218032103921863600365139839348796683 : Rat) / 260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385)
def q11EdgeS005G031082P05LogH2 : Rat := ((10206314750368107040625111317546377311376226123385068038737600807405523863648 : Rat) / 51006830721948499783534167085909985124566015858916507413737889001747963920865)
def q11EdgeS005G031082P05LogH3 : Rat := ((286022657273660019847934487346844863628743965186295 : Rat) / 2001101566773624389983243012377691174331236490248077)
def q11EdgeS005G031082P05LogH4 : Rat := ((6234196702738090972420852 : Rat) / 56076627719207158229861739)
def q11EdgeS005G031082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P05LogP1 : Rat := ((3460289492851169102881 : Rat) / 5097875247200650748169249)
def q11EdgeS005G031082P05LogP2 : Rat := ((11973603374336201069952871294603246362500161 : Rat) / 25988332036021095973808350810099885380925149224001)
def q11EdgeS005G031082P05LogP3 : Rat := ((41432133947782860279943736159537467482024032219807700558588063841 : Rat) / 132485274602463635801387446976389571752119521711471447827890620783760945249)
def q11EdgeS005G031082P05LogP4 : Rat := ((143367177765915260407173250667535812732408324070251126002180767148426343651578725025921 : Rat) / 675393402014480403639908805605001729833432459443158781075338975034452721746067991097429652474448001)
def q11EdgeS005G031082P05LogP5 : Rat := ((496091938843122323430980182728997312879459323748003851619966446987854776896857178914773136941790961040778401 : Rat) / 3443071306252257776705239659150311596242117883113823629701990686196317692613494941969193487848657626358158160539402597721249)
def q11EdgeS005G031082P05LogP6 : Rat := ((1716621723467020942770442458589081013508959453754912843223016450802548415348172659177561779368828238278369256707376465637091673281 : Rat) / 17552347986490196091328483448681702228397111148472586795084819795823663531500247244341025326414743667315935335274439076508681008242548057605975672001)
theorem q11EdgeS005G031082P05LogH6_exact : hsum (q11EdgeS005G031082P05LogY ^ 2) 6 0 = q11EdgeS005G031082P05LogH6 := by
  have hBridge1 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge8 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082P05LogH5_exact : hsum (q11EdgeS005G031082P05LogY ^ 2) 5 1 = q11EdgeS005G031082P05LogH5 := by
  have hBridge1 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge8 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3460289492851169102881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5097875247200650748169249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH6)) = q11EdgeS005G031082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P05LogY ^ 2) 5 0 q11EdgeS005G031082P05LogH6 q11EdgeS005G031082P05LogH5 q11EdgeS005G031082P05LogH6_exact hBridge32
theorem q11EdgeS005G031082P05LogH4_exact : hsum (q11EdgeS005G031082P05LogY ^ 2) 4 2 = q11EdgeS005G031082P05LogH4 := by
  have hBridge1 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge8 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P05LogH4 = N3.frac (6234196702738090972420852) (56076627719207158229861739) := by simp only [q11EdgeS005G031082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56076627719207158229861739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3460289492851169102881 : Int) * (1 : Int) * (56076627719207158229861739 : Int) = (3460289492851169102881 : Int) * 5097875247200650748169249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH5) = N3.frac (3460289492851169102881) (56076627719207158229861739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56076627719207158229861739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (56076627719207158229861739 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56076627719207158229861739 + (3460289492851169102881 : Int) * 9) * (56076627719207158229861739 : Int) = (6234196702738090972420852 : Int) * 9 * 56076627719207158229861739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH5)) = N3.frac (6234196702738090972420852) (56076627719207158229861739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56076627719207158229861739 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56076627719207158229861739 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6234196702738090972420852 : Int) * 56076627719207158229861739 = (6234196702738090972420852 : Int) * 56076627719207158229861739 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH5)) = q11EdgeS005G031082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P05LogY ^ 2) 4 1 q11EdgeS005G031082P05LogH5 q11EdgeS005G031082P05LogH4 q11EdgeS005G031082P05LogH5_exact hBridge32
theorem q11EdgeS005G031082P05LogH3_exact : hsum (q11EdgeS005G031082P05LogY ^ 2) 3 3 = q11EdgeS005G031082P05LogH3 := by
  have hBridge1 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge8 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P05LogH3 = N3.frac (286022657273660019847934487346844863628743965186295) (2001101566773624389983243012377691174331236490248077) := by simp only [q11EdgeS005G031082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P05LogH4 = N3.frac (6234196702738090972420852) (56076627719207158229861739) := by simp only [q11EdgeS005G031082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56076627719207158229861739 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (285871652396232055711891858911098739190176641464011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3460289492851169102881 : Int) * (6234196702738090972420852 : Int) * (285871652396232055711891858911098739190176641464011 : Int) = (21572125346852019434661205106589205509617674612 : Int) * 5097875247200650748169249 * 56076627719207158229861739 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH4) = N3.frac (21572125346852019434661205106589205509617674612) (285871652396232055711891858911098739190176641464011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (285871652396232055711891858911098739190176641464011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2001101566773624389983243012377691174331236490248077 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 285871652396232055711891858911098739190176641464011 + (21572125346852019434661205106589205509617674612 : Int) * 7) * (2001101566773624389983243012377691174331236490248077 : Int) = (286022657273660019847934487346844863628743965186295 : Int) * 7 * 285871652396232055711891858911098739190176641464011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH4)) = N3.frac (286022657273660019847934487346844863628743965186295) (2001101566773624389983243012377691174331236490248077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2001101566773624389983243012377691174331236490248077 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2001101566773624389983243012377691174331236490248077 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (286022657273660019847934487346844863628743965186295 : Int) * 2001101566773624389983243012377691174331236490248077 = (286022657273660019847934487346844863628743965186295 : Int) * 2001101566773624389983243012377691174331236490248077 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH4)) = q11EdgeS005G031082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P05LogY ^ 2) 3 2 q11EdgeS005G031082P05LogH4 q11EdgeS005G031082P05LogH3 q11EdgeS005G031082P05LogH4_exact hBridge32
theorem q11EdgeS005G031082P05LogH2_exact : hsum (q11EdgeS005G031082P05LogY ^ 2) 2 4 = q11EdgeS005G031082P05LogH2 := by
  have hBridge1 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge8 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P05LogH2 = N3.frac (10206314750368107040625111317546377311376226123385068038737600807405523863648) (51006830721948499783534167085909985124566015858916507413737889001747963920865) := by simp only [q11EdgeS005G031082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P05LogH3 = N3.frac (286022657273660019847934487346844863628743965186295) (2001101566773624389983243012377691174331236490248077) := by simp only [q11EdgeS005G031082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2001101566773624389983243012377691174331236490248077 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10201366144389699956706833417181997024913203171783301482747577800349592784173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3460289492851169102881 : Int) * (286022657273660019847934487346844863628743965186295 : Int) * (10201366144389699956706833417181997024913203171783301482747577800349592784173 : Int) = (989721195681416783655580072876057292604590320353311198004601411186215895 : Int) * 5097875247200650748169249 * 2001101566773624389983243012377691174331236490248077 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH3) = N3.frac (989721195681416783655580072876057292604590320353311198004601411186215895) (10201366144389699956706833417181997024913203171783301482747577800349592784173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10201366144389699956706833417181997024913203171783301482747577800349592784173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (51006830721948499783534167085909985124566015858916507413737889001747963920865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10201366144389699956706833417181997024913203171783301482747577800349592784173 + (989721195681416783655580072876057292604590320353311198004601411186215895 : Int) * 5) * (51006830721948499783534167085909985124566015858916507413737889001747963920865 : Int) = (10206314750368107040625111317546377311376226123385068038737600807405523863648 : Int) * 5 * 10201366144389699956706833417181997024913203171783301482747577800349592784173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH3)) = N3.frac (10206314750368107040625111317546377311376226123385068038737600807405523863648) (51006830721948499783534167085909985124566015858916507413737889001747963920865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51006830721948499783534167085909985124566015858916507413737889001747963920865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51006830721948499783534167085909985124566015858916507413737889001747963920865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10206314750368107040625111317546377311376226123385068038737600807405523863648 : Int) * 51006830721948499783534167085909985124566015858916507413737889001747963920865 = (10206314750368107040625111317546377311376226123385068038737600807405523863648 : Int) * 51006830721948499783534167085909985124566015858916507413737889001747963920865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH3)) = q11EdgeS005G031082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P05LogY ^ 2) 2 3 q11EdgeS005G031082P05LogH3 q11EdgeS005G031082P05LogH2 q11EdgeS005G031082P05LogH3_exact hBridge32
theorem q11EdgeS005G031082P05LogH1_exact : hsum (q11EdgeS005G031082P05LogY ^ 2) 1 5 = q11EdgeS005G031082P05LogH1 := by
  have hBridge1 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge8 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P05LogH1 = N3.frac (86710803395549749130816028281579607722411984705742311119590896963218032103921863600365139839348796683) (260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385) := by simp only [q11EdgeS005G031082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P05LogH2 = N3.frac (10206314750368107040625111317546377311376226123385068038737600807405523863648) (51006830721948499783534167085909985124566015858916507413737889001747963920865) := by simp only [q11EdgeS005G031082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51006830721948499783534167085909985124566015858916507413737889001747963920865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3460289492851169102881 : Int) * (10206314750368107040625111317546377311376226123385068038737600807405523863648 : Int) * (260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 : Int) = (35316803691430663694398228937719060454819077203600881589061833796599479843138076195001105127969888 : Int) * 5097875247200650748169249 * 51006830721948499783534167085909985124566015858916507413737889001747963920865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH2) = N3.frac (35316803691430663694398228937719060454819077203600881589061833796599479843138076195001105127969888) (260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 + (35316803691430663694398228937719060454819077203600881589061833796599479843138076195001105127969888 : Int) * 3) * (260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 : Int) = (86710803395549749130816028281579607722411984705742311119590896963218032103921863600365139839348796683 : Int) * 3 * 260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH2)) = N3.frac (86710803395549749130816028281579607722411984705742311119590896963218032103921863600365139839348796683) (260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (86710803395549749130816028281579607722411984705742311119590896963218032103921863600365139839348796683 : Int) * 260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 = (86710803395549749130816028281579607722411984705742311119590896963218032103921863600365139839348796683 : Int) * 260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH2)) = q11EdgeS005G031082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P05LogY ^ 2) 1 4 q11EdgeS005G031082P05LogH2 q11EdgeS005G031082P05LogH1 q11EdgeS005G031082P05LogH2_exact hBridge32
theorem q11EdgeS005G031082P05LogH0_exact : hsum (q11EdgeS005G031082P05LogY ^ 2) 0 6 = q11EdgeS005G031082P05LogH0 := by
  have hBridge1 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge8 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P05LogH0 = N3.frac (1325882497389025548304734148457473370575282616881156911575192798697407815497661588534385591032084839801957005790441916101224588) (1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865) := by simp only [q11EdgeS005G031082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P05LogH1 = N3.frac (86710803395549749130816028281579607722411984705742311119590896963218032103921863600365139839348796683) (260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385) := by simp only [q11EdgeS005G031082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3460289492851169102881 : Int) * (86710803395549749130816028281579607722411984705742311119590896963218032103921863600365139839348796683 : Int) * (1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 : Int) = (300044481906304273216879684603406022067231882334814139926384511825503841466035876246098210351653654066113982771915978543723 : Int) * 5097875247200650748169249 * 260026459775574955401364890157925665985871496885616130714005505388264297872236176572510416202662480385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH1) = N3.frac (300044481906304273216879684603406022067231882334814139926384511825503841466035876246098210351653654066113982771915978543723) (1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 + (300044481906304273216879684603406022067231882334814139926384511825503841466035876246098210351653654066113982771915978543723 : Int) * 1) * (1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 : Int) = (1325882497389025548304734148457473370575282616881156911575192798697407815497661588534385591032084839801957005790441916101224588 : Int) * 1 * 1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH1)) = N3.frac (1325882497389025548304734148457473370575282616881156911575192798697407815497661588534385591032084839801957005790441916101224588) (1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1325882497389025548304734148457473370575282616881156911575192798697407815497661588534385591032084839801957005790441916101224588 : Int) * 1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 = (1325882497389025548304734148457473370575282616881156911575192798697407815497661588534385591032084839801957005790441916101224588 : Int) * 1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P05LogY ^ 2) * q11EdgeS005G031082P05LogH1)) = q11EdgeS005G031082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P05LogY ^ 2) 0 5 q11EdgeS005G031082P05LogH1 q11EdgeS005G031082P05LogH0 q11EdgeS005G031082P05LogH1_exact hBridge32
theorem q11EdgeS005G031082P05LogP0_exact : (q11EdgeS005G031082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P05LogP0 := by
  have hBridge1 : q11EdgeS005G031082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082P05LogP1_exact : (q11EdgeS005G031082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P05LogP1 := by
  have hBridge1 : q11EdgeS005G031082P05LogP1 = N3.frac (3460289492851169102881) (5097875247200650748169249) := by simp only [q11EdgeS005G031082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge10 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3460289492851169102881 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 1 * 5097875247200650748169249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P05LogP0 * (q11EdgeS005G031082P05LogY ^ 2)) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3460289492851169102881 : Int) * 5097875247200650748169249 = (3460289492851169102881 : Int) * 5097875247200650748169249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P05LogP0 * (q11EdgeS005G031082P05LogY ^ 2)) = q11EdgeS005G031082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P05LogY ^ 2) 0 q11EdgeS005G031082P05LogP0 q11EdgeS005G031082P05LogP1 q11EdgeS005G031082P05LogP0_exact hBridge19
theorem q11EdgeS005G031082P05LogP2_exact : (q11EdgeS005G031082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P05LogP2 := by
  have hBridge1 : q11EdgeS005G031082P05LogP2 = N3.frac (11973603374336201069952871294603246362500161) (25988332036021095973808350810099885380925149224001) := by simp only [q11EdgeS005G031082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P05LogP1 = N3.frac (3460289492851169102881) (5097875247200650748169249) := by simp only [q11EdgeS005G031082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge10 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge9.trans hBridge8
  have hInt11 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25988332036021095973808350810099885380925149224001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3460289492851169102881 : Int) * (3460289492851169102881 : Int) * (25988332036021095973808350810099885380925149224001 : Int) = (11973603374336201069952871294603246362500161 : Int) * 5097875247200650748169249 * 5097875247200650748169249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P05LogP1 * (q11EdgeS005G031082P05LogY ^ 2)) = N3.frac (11973603374336201069952871294603246362500161) (25988332036021095973808350810099885380925149224001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25988332036021095973808350810099885380925149224001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25988332036021095973808350810099885380925149224001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11973603374336201069952871294603246362500161 : Int) * 25988332036021095973808350810099885380925149224001 = (11973603374336201069952871294603246362500161 : Int) * 25988332036021095973808350810099885380925149224001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P05LogP1 * (q11EdgeS005G031082P05LogY ^ 2)) = q11EdgeS005G031082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P05LogY ^ 2) 1 q11EdgeS005G031082P05LogP1 q11EdgeS005G031082P05LogP2 q11EdgeS005G031082P05LogP1_exact hBridge19
theorem q11EdgeS005G031082P05LogP3_exact : (q11EdgeS005G031082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P05LogP3 := by
  have hBridge1 : q11EdgeS005G031082P05LogP3 = N3.frac (41432133947782860279943736159537467482024032219807700558588063841) (132485274602463635801387446976389571752119521711471447827890620783760945249) := by simp only [q11EdgeS005G031082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P05LogP2 = N3.frac (11973603374336201069952871294603246362500161) (25988332036021095973808350810099885380925149224001) := by simp only [q11EdgeS005G031082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge10 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge9.trans hBridge8
  have hInt11 : (25988332036021095973808350810099885380925149224001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (132485274602463635801387446976389571752119521711471447827890620783760945249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11973603374336201069952871294603246362500161 : Int) * (3460289492851169102881 : Int) * (132485274602463635801387446976389571752119521711471447827890620783760945249 : Int) = (41432133947782860279943736159537467482024032219807700558588063841 : Int) * 25988332036021095973808350810099885380925149224001 * 5097875247200650748169249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P05LogP2 * (q11EdgeS005G031082P05LogY ^ 2)) = N3.frac (41432133947782860279943736159537467482024032219807700558588063841) (132485274602463635801387446976389571752119521711471447827890620783760945249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132485274602463635801387446976389571752119521711471447827890620783760945249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (132485274602463635801387446976389571752119521711471447827890620783760945249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41432133947782860279943736159537467482024032219807700558588063841 : Int) * 132485274602463635801387446976389571752119521711471447827890620783760945249 = (41432133947782860279943736159537467482024032219807700558588063841 : Int) * 132485274602463635801387446976389571752119521711471447827890620783760945249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P05LogP2 * (q11EdgeS005G031082P05LogY ^ 2)) = q11EdgeS005G031082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P05LogY ^ 2) 2 q11EdgeS005G031082P05LogP2 q11EdgeS005G031082P05LogP3 q11EdgeS005G031082P05LogP2_exact hBridge19
theorem q11EdgeS005G031082P05LogP4_exact : (q11EdgeS005G031082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P05LogP4 := by
  have hBridge1 : q11EdgeS005G031082P05LogP4 = N3.frac (143367177765915260407173250667535812732408324070251126002180767148426343651578725025921) (675393402014480403639908805605001729833432459443158781075338975034452721746067991097429652474448001) := by simp only [q11EdgeS005G031082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P05LogP3 = N3.frac (41432133947782860279943736159537467482024032219807700558588063841) (132485274602463635801387446976389571752119521711471447827890620783760945249) := by simp only [q11EdgeS005G031082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge10 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge9.trans hBridge8
  have hInt11 : (132485274602463635801387446976389571752119521711471447827890620783760945249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (675393402014480403639908805605001729833432459443158781075338975034452721746067991097429652474448001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41432133947782860279943736159537467482024032219807700558588063841 : Int) * (3460289492851169102881 : Int) * (675393402014480403639908805605001729833432459443158781075338975034452721746067991097429652474448001 : Int) = (143367177765915260407173250667535812732408324070251126002180767148426343651578725025921 : Int) * 132485274602463635801387446976389571752119521711471447827890620783760945249 * 5097875247200650748169249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P05LogP3 * (q11EdgeS005G031082P05LogY ^ 2)) = N3.frac (143367177765915260407173250667535812732408324070251126002180767148426343651578725025921) (675393402014480403639908805605001729833432459443158781075338975034452721746067991097429652474448001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675393402014480403639908805605001729833432459443158781075338975034452721746067991097429652474448001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (675393402014480403639908805605001729833432459443158781075338975034452721746067991097429652474448001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (143367177765915260407173250667535812732408324070251126002180767148426343651578725025921 : Int) * 675393402014480403639908805605001729833432459443158781075338975034452721746067991097429652474448001 = (143367177765915260407173250667535812732408324070251126002180767148426343651578725025921 : Int) * 675393402014480403639908805605001729833432459443158781075338975034452721746067991097429652474448001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P05LogP3 * (q11EdgeS005G031082P05LogY ^ 2)) = q11EdgeS005G031082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P05LogY ^ 2) 3 q11EdgeS005G031082P05LogP3 q11EdgeS005G031082P05LogP4 q11EdgeS005G031082P05LogP3_exact hBridge19
theorem q11EdgeS005G031082P05LogP5_exact : (q11EdgeS005G031082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P05LogP5 := by
  have hBridge1 : q11EdgeS005G031082P05LogP5 = N3.frac (496091938843122323430980182728997312879459323748003851619966446987854776896857178914773136941790961040778401) (3443071306252257776705239659150311596242117883113823629701990686196317692613494941969193487848657626358158160539402597721249) := by simp only [q11EdgeS005G031082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P05LogP4 = N3.frac (143367177765915260407173250667535812732408324070251126002180767148426343651578725025921) (675393402014480403639908805605001729833432459443158781075338975034452721746067991097429652474448001) := by simp only [q11EdgeS005G031082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge10 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge9.trans hBridge8
  have hInt11 : (675393402014480403639908805605001729833432459443158781075338975034452721746067991097429652474448001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3443071306252257776705239659150311596242117883113823629701990686196317692613494941969193487848657626358158160539402597721249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (143367177765915260407173250667535812732408324070251126002180767148426343651578725025921 : Int) * (3460289492851169102881 : Int) * (3443071306252257776705239659150311596242117883113823629701990686196317692613494941969193487848657626358158160539402597721249 : Int) = (496091938843122323430980182728997312879459323748003851619966446987854776896857178914773136941790961040778401 : Int) * 675393402014480403639908805605001729833432459443158781075338975034452721746067991097429652474448001 * 5097875247200650748169249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P05LogP4 * (q11EdgeS005G031082P05LogY ^ 2)) = N3.frac (496091938843122323430980182728997312879459323748003851619966446987854776896857178914773136941790961040778401) (3443071306252257776705239659150311596242117883113823629701990686196317692613494941969193487848657626358158160539402597721249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3443071306252257776705239659150311596242117883113823629701990686196317692613494941969193487848657626358158160539402597721249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3443071306252257776705239659150311596242117883113823629701990686196317692613494941969193487848657626358158160539402597721249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (496091938843122323430980182728997312879459323748003851619966446987854776896857178914773136941790961040778401 : Int) * 3443071306252257776705239659150311596242117883113823629701990686196317692613494941969193487848657626358158160539402597721249 = (496091938843122323430980182728997312879459323748003851619966446987854776896857178914773136941790961040778401 : Int) * 3443071306252257776705239659150311596242117883113823629701990686196317692613494941969193487848657626358158160539402597721249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P05LogP4 * (q11EdgeS005G031082P05LogY ^ 2)) = q11EdgeS005G031082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P05LogY ^ 2) 4 q11EdgeS005G031082P05LogP4 q11EdgeS005G031082P05LogP5 q11EdgeS005G031082P05LogP4_exact hBridge19
theorem q11EdgeS005G031082P05LogP6_exact : (q11EdgeS005G031082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P05LogP6 := by
  have hBridge1 : q11EdgeS005G031082P05LogP6 = N3.frac (1716621723467020942770442458589081013508959453754912843223016450802548415348172659177561779368828238278369256707376465637091673281) (17552347986490196091328483448681702228397111148472586795084819795823663531500247244341025326414743667315935335274439076508681008242548057605975672001) := by simp only [q11EdgeS005G031082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P05LogP5 = N3.frac (496091938843122323430980182728997312879459323748003851619966446987854776896857178914773136941790961040778401) (3443071306252257776705239659150311596242117883113823629701990686196317692613494941969193487848657626358158160539402597721249) := by simp only [q11EdgeS005G031082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge10 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge9.trans hBridge8
  have hInt11 : (3443071306252257776705239659150311596242117883113823629701990686196317692613494941969193487848657626358158160539402597721249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17552347986490196091328483448681702228397111148472586795084819795823663531500247244341025326414743667315935335274439076508681008242548057605975672001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (496091938843122323430980182728997312879459323748003851619966446987854776896857178914773136941790961040778401 : Int) * (3460289492851169102881 : Int) * (17552347986490196091328483448681702228397111148472586795084819795823663531500247244341025326414743667315935335274439076508681008242548057605975672001 : Int) = (1716621723467020942770442458589081013508959453754912843223016450802548415348172659177561779368828238278369256707376465637091673281 : Int) * 3443071306252257776705239659150311596242117883113823629701990686196317692613494941969193487848657626358158160539402597721249 * 5097875247200650748169249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P05LogP5 * (q11EdgeS005G031082P05LogY ^ 2)) = N3.frac (1716621723467020942770442458589081013508959453754912843223016450802548415348172659177561779368828238278369256707376465637091673281) (17552347986490196091328483448681702228397111148472586795084819795823663531500247244341025326414743667315935335274439076508681008242548057605975672001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17552347986490196091328483448681702228397111148472586795084819795823663531500247244341025326414743667315935335274439076508681008242548057605975672001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17552347986490196091328483448681702228397111148472586795084819795823663531500247244341025326414743667315935335274439076508681008242548057605975672001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1716621723467020942770442458589081013508959453754912843223016450802548415348172659177561779368828238278369256707376465637091673281 : Int) * 17552347986490196091328483448681702228397111148472586795084819795823663531500247244341025326414743667315935335274439076508681008242548057605975672001 = (1716621723467020942770442458589081013508959453754912843223016450802548415348172659177561779368828238278369256707376465637091673281 : Int) * 17552347986490196091328483448681702228397111148472586795084819795823663531500247244341025326414743667315935335274439076508681008242548057605975672001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P05LogP5 * (q11EdgeS005G031082P05LogY ^ 2)) = q11EdgeS005G031082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P05LogY ^ 2) 5 q11EdgeS005G031082P05LogP5 q11EdgeS005G031082P05LogP6 q11EdgeS005G031082P05LogP5_exact hBridge19
def q11EdgeS005G031082P05LogPositive : QI := ⟨((28652316045 : Rat) / 549755813888), ((14326158023 : Rat) / 274877906944)⟩
theorem q11EdgeS005G031082P05LogPositive_exact : logPos q11EdgeS005G031082P05LogArgument q11EdgeS005G031082P05LogK = q11EdgeS005G031082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082P05LogArgument q11EdgeS005G031082P05LogK q11EdgeS005G031082P05LogDown q11EdgeS005G031082P05LogUp q11EdgeS005G031082P05LogY q11EdgeS005G031082P05LogH0 q11EdgeS005G031082P05LogP6 q11EdgeS005G031082P05LogPositive
    q11EdgeS005G031082P05LogDown_exact q11EdgeS005G031082P05LogUp_exact q11EdgeS005G031082P05LogY_exact q11EdgeS005G031082P05LogH0_exact q11EdgeS005G031082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P05LogDown = N3.frac (1158335853167) (1099511627776) := by simp only [q11EdgeS005G031082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P05LogUp = N3.frac (72395990823) (68719476736) := by simp only [q11EdgeS005G031082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P05LogY = N3.frac (58824225391) (2257847480943) := by simp only [q11EdgeS005G031082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082P05LogH0 = N3.frac (1325882497389025548304734148457473370575282616881156911575192798697407815497661588534385591032084839801957005790441916101224588) (1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865) := by simp only [q11EdgeS005G031082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P05LogP6 = N3.frac (1716621723467020942770442458589081013508959453754912843223016450802548415348172659177561779368828238278369256707376465637091673281) (17552347986490196091328483448681702228397111148472586795084819795823663531500247244341025326414743667315935335274439076508681008242548057605975672001) := by simp only [q11EdgeS005G031082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1158335853167 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2257847480943 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2257847480943 ≤ (58824225391 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G031082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (58824225391 : Int) * (1325882497389025548304734148457473370575282616881156911575192798697407815497661588534385591032084839801957005790441916101224588 : Int) * (2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695 : Int) = (77994010868394007863335039501196868529100891988941475627336598034856408546279388117389799360574106929144446711508447386232347135623113908 : Int) * 2257847480943 * 1325582452907119244031517268772869964553215384998822097435266414185582311656195552658139492821733186147890891807670000122680865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogH0) = N3.frac (77994010868394007863335039501196868529100891988941475627336598034856408546279388117389799360574106929144446711508447386232347135623113908) (2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (77994010868394007863335039501196868529100891988941475627336598034856408546279388117389799360574106929144446711508447386232347135623113908 : Int) * (2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695 : Int) = (155988021736788015726670079002393737058201783977882951254673196069712817092558776234779598721148213858288893423016894772464694271246227816 : Int) * 1 * 2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogH0)) = N3.frac (155988021736788015726670079002393737058201783977882951254673196069712817092558776234779598721148213858288893423016894772464694271246227816) (2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17552347986490196091328483448681702228397111148472586795084819795823663531500247244341025326414743667315935335274439076508681008242548057605975672001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39630524685931827440772121120950450590603647047237211757373186110019558296427448570217061445275293306904346238871274398472448661731982551417269822291199466176943 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (58824225391 : Int) * (1716621723467020942770442458589081013508959453754912843223016450802548415348172659177561779368828238278369256707376465637091673281 : Int) * (39630524685931827440772121120950450590603647047237211757373186110019558296427448570217061445275293306904346238871274398472448661731982551417269822291199466176943 : Int) = (100978943172310913892845819156840285390209746705559234363311366580909970821630792243444718799418966008052246956479851746925246998810876477871 : Int) * 2257847480943 * 17552347986490196091328483448681702228397111148472586795084819795823663531500247244341025326414743667315935335274439076508681008242548057605975672001 := by decide +kernel
  have hBridge31 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogP6) = N3.frac (100978943172310913892845819156840285390209746705559234363311366580909970821630792243444718799418966008052246956479851746925246998810876477871) (39630524685931827440772121120950450590603647047237211757373186110019558296427448570217061445275293306904346238871274398472448661731982551417269822291199466176943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2257847480943 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (58824225391 : Int) * (58824225391 : Int) * (5097875247200650748169249 : Int) = (3460289492851169102881 : Int) * 2257847480943 * 2257847480943 := by decide +kernel
  have hBridge36 : (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) = N3.frac (3460289492851169102881) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G031082P05LogY ^ 2) = (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogY) := pow_two q11EdgeS005G031082P05LogY
  have hBridge38 : (q11EdgeS005G031082P05LogY ^ 2) = N3.frac (3460289492851169102881) (5097875247200650748169249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5097875247200650748169249 - (3460289492851169102881 : Int) * 1) * (5097875247200650748169249 : Int) = (5094414957707799579066368 : Int) * 1 * 5097875247200650748169249 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G031082P05LogY ^ 2)) = N3.frac (5094414957707799579066368) (5097875247200650748169249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39630524685931827440772121120950450590603647047237211757373186110019558296427448570217061445275293306904346238871274398472448661731982551417269822291199466176943 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5097875247200650748169249 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (39603624638065373390188113896152428254529131904930162428956901809989053194940194708804291138566953622573219191210823165012980171836462570326714476930810014334976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5094414957707799579066368 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (100978943172310913892845819156840285390209746705559234363311366580909970821630792243444718799418966008052246956479851746925246998810876477871 : Int) * 5097875247200650748169249 * (39603624638065373390188113896152428254529131904930162428956901809989053194940194708804291138566953622573219191210823165012980171836462570326714476930810014334976 : Int) = (100978943172310913892845819156840285390209746705559234363311366580909970821630792243444718799418966008052246956479851746925246998810876477871 : Int) * 39630524685931827440772121120950450590603647047237211757373186110019558296427448570217061445275293306904346238871274398472448661731982551417269822291199466176943 * (5094414957707799579066368 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogP6) / ((1 : Rat) - (q11EdgeS005G031082P05LogY ^ 2))) = N3.frac (100978943172310913892845819156840285390209746705559234363311366580909970821630792243444718799418966008052246956479851746925246998810876477871) (39603624638065373390188113896152428254529131904930162428956901809989053194940194708804291138566953622573219191210823165012980171836462570326714476930810014334976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (39603624638065373390188113896152428254529131904930162428956901809989053194940194708804291138566953622573219191210823165012980171836462570326714476930810014334976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19801812319032686695094056948076214127264565952465081214478450904994526597470097354402145569283476811286609595605411582506490085918231285163357238465405007167488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (100978943172310913892845819156840285390209746705559234363311366580909970821630792243444718799418966008052246956479851746925246998810876477871 : Int) * (19801812319032686695094056948076214127264565952465081214478450904994526597470097354402145569283476811286609595605411582506490085918231285163357238465405007167488 : Int) = (100978943172310913892845819156840285390209746705559234363311366580909970821630792243444718799418966008052246956479851746925246998810876477871 : Int) * 1 * 39603624638065373390188113896152428254529131904930162428956901809989053194940194708804291138566953622573219191210823165012980171836462570326714476930810014334976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogP6) / ((1 : Rat) - (q11EdgeS005G031082P05LogY ^ 2)))) = N3.frac (100978943172310913892845819156840285390209746705559234363311366580909970821630792243444718799418966008052246956479851746925246998810876477871) (19801812319032686695094056948076214127264565952465081214478450904994526597470097354402145569283476811286609595605411582506490085918231285163357238465405007167488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G031082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G031082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G031082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G031082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((72395990823 : Int) * 1099511627776 - (1158335853167 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G031082P05LogUp - q11EdgeS005G031082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1158335853167 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1158335853167 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1158335853167 : Int) = (1 : Int) * 1099511627776 * (1158335853167 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G031082P05LogUp - q11EdgeS005G031082P05LogDown) / q11EdgeS005G031082P05LogDown) = N3.frac (1) (1158335853167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (19801812319032686695094056948076214127264565952465081214478450904994526597470097354402145569283476811286609595605411582506490085918231285163357238465405007167488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2541232580942528125870403975003114146332285963899685422524734532807630913341995827148275348058046190781781564769361153088332894359506348262630845603060309253160960 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((155988021736788015726670079002393737058201783977882951254673196069712817092558776234779598721148213858288893423016894772464694271246227816 : Int) * 19801812319032686695094056948076214127264565952465081214478450904994526597470097354402145569283476811286609595605411582506490085918231285163357238465405007167488 - (100978943172310913892845819156840285390209746705559234363311366580909970821630792243444718799418966008052246956479851746925246998810876477871 : Int) * 2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695) * (2541232580942528125870403975003114146332285963899685422524734532807630913341995827148275348058046190781781564769361153088332894359506348262630845603060309253160960 : Int) = (132444618526523706750539917900282749532079288992584272175720129241606220883464044675091409981225161476636113363177933674812194066986018140056355400968764037288603 : Int) * 2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695 * 19801812319032686695094056948076214127264565952465081214478450904994526597470097354402145569283476811286609595605411582506490085918231285163357238465405007167488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogP6) / ((1 : Rat) - (q11EdgeS005G031082P05LogY ^ 2))))) = N3.frac (132444618526523706750539917900282749532079288992584272175720129241606220883464044675091409981225161476636113363177933674812194066986018140056355400968764037288603) (2541232580942528125870403975003114146332285963899685422524734532807630913341995827148275348058046190781781564769361153088332894359506348262630845603060309253160960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G031082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2541232580942528125870403975003114146332285963899685422524734532807630913341995827148275348058046190781781564769361153088332894359506348262630845603060309253160960 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2541232580942528125870403975003114146332285963899685422524734532807630913341995827148275348058046190781781564769361153088332894359506348262630845603060309253160960 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((132444618526523706750539917900282749532079288992584272175720129241606220883464044675091409981225161476636113363177933674812194066986018140056355400968764037288603 : Int) * 1 + (0 : Int) * 2541232580942528125870403975003114146332285963899685422524734532807630913341995827148275348058046190781781564769361153088332894359506348262630845603060309253160960) * (2541232580942528125870403975003114146332285963899685422524734532807630913341995827148275348058046190781781564769361153088332894359506348262630845603060309253160960 : Int) = (132444618526523706750539917900282749532079288992584272175720129241606220883464044675091409981225161476636113363177933674812194066986018140056355400968764037288603 : Int) * 2541232580942528125870403975003114146332285963899685422524734532807630913341995827148275348058046190781781564769361153088332894359506348262630845603060309253160960 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogP6) / ((1 : Rat) - (q11EdgeS005G031082P05LogY ^ 2))))) + ((q11EdgeS005G031082P05LogK : Rat) * L2.lo)) = N3.frac (132444618526523706750539917900282749532079288992584272175720129241606220883464044675091409981225161476636113363177933674812194066986018140056355400968764037288603) (2541232580942528125870403975003114146332285963899685422524734532807630913341995827148275348058046190781781564769361153088332894359506348262630845603060309253160960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (19801812319032686695094056948076214127264565952465081214478450904994526597470097354402145569283476811286609595605411582506490085918231285163357238465405007167488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((155988021736788015726670079002393737058201783977882951254673196069712817092558776234779598721148213858288893423016894772464694271246227816 : Int) * 19801812319032686695094056948076214127264565952465081214478450904994526597470097354402145569283476811286609595605411582506490085918231285163357238465405007167488 + (100978943172310913892845819156840285390209746705559234363311366580909970821630792243444718799418966008052246956479851746925246998810876477871 : Int) * 2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695) * (7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 : Int) = (397333855579571120329373539943527652293729147728519836277621892688099273110141886292574907476331194457360773565086404850636812357447540265301506391990666999826479 : Int) * 2992963002078582112287479752997027926286983059490502383716419974279009503282519874848179961512653905307280751920361465423227492000158255695 * 19801812319032686695094056948076214127264565952465081214478450904994526597470097354402145569283476811286609595605411582506490085918231285163357238465405007167488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogP6) / ((1 : Rat) - (q11EdgeS005G031082P05LogY ^ 2))))) = N3.frac (397333855579571120329373539943527652293729147728519836277621892688099273110141886292574907476331194457360773565086404850636812357447540265301506391990666999826479) (7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1158335853167 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((397333855579571120329373539943527652293729147728519836277621892688099273110141886292574907476331194457360773565086404850636812357447540265301506391990666999826479 : Int) * 1158335853167 + (1 : Int) * 7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880) * (7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 : Int) = (397333855586152715573951070923022218841893956907963697244542970530363371274739393874461180761933982758068299818378668100653192102979135466278802435528295544195119 : Int) * 7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 * 1158335853167 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogP6) / ((1 : Rat) - (q11EdgeS005G031082P05LogY ^ 2))))) + ((q11EdgeS005G031082P05LogUp - q11EdgeS005G031082P05LogDown) / q11EdgeS005G031082P05LogDown)) = N3.frac (397333855586152715573951070923022218841893956907963697244542970530363371274739393874461180761933982758068299818378668100653192102979135466278802435528295544195119) (7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G031082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((397333855586152715573951070923022218841893956907963697244542970530363371274739393874461180761933982758068299818378668100653192102979135466278802435528295544195119 : Int) * 1 + (0 : Int) * 7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880) * (7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 : Int) = (397333855586152715573951070923022218841893956907963697244542970530363371274739393874461180761933982758068299818378668100653192102979135466278802435528295544195119 : Int) * 7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogP6) / ((1 : Rat) - (q11EdgeS005G031082P05LogY ^ 2))))) + ((q11EdgeS005G031082P05LogUp - q11EdgeS005G031082P05LogDown) / q11EdgeS005G031082P05LogDown)) + ((q11EdgeS005G031082P05LogK : Rat) * L2.hi)) = N3.frac (397333855586152715573951070923022218841893956907963697244542970530363371274739393874461180761933982758068299818378668100653192102979135466278802435528295544195119) (7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2541232580942528125870403975003114146332285963899685422524734532807630913341995827148275348058046190781781564769361153088332894359506348262630845603060309253160960 : Nat) := by decide +kernel
  have hInt113 : (57304632090 : Int) * 2541232580942528125870403975003114146332285963899685422524734532807630913341995827148275348058046190781781564769361153088332894359506348262630845603060309253160960 ≤ (132444618526523706750539917900282749532079288992584272175720129241606220883464044675091409981225161476636113363177933674812194066986018140056355400968764037288603 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (132444618526523706750539917900282749532079288992584272175720129241606220883464044675091409981225161476636113363177933674812194066986018140056355400968764037288603 : Int) * 1099511627776 < ((57304632090 : Int)+1) * 2541232580942528125870403975003114146332285963899685422524734532807630913341995827148275348058046190781781564769361153088332894359506348262630845603060309253160960 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogP6) / ((1 : Rat) - (q11EdgeS005G031082P05LogY ^ 2))))) + ((q11EdgeS005G031082P05LogK : Rat) * L2.lo))) = N3.frac (57304632090) 1099511627776 := root129_rdn_cert (57304632090 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 : Nat) := by decide +kernel
  have hInt117 : ((57304632092 : Int)-1) * 7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 < (397333855586152715573951070923022218841893956907963697244542970530363371274739393874461180761933982758068299818378668100653192102979135466278802435528295544195119 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (397333855586152715573951070923022218841893956907963697244542970530363371274739393874461180761933982758068299818378668100653192102979135466278802435528295544195119 : Int) * 1099511627776 ≤ (57304632092 : Int) * 7623697742827584377611211925009342438996857891699056267574203598422892740025987481444826044174138572345344694308083459264998683078519044787892536809180927759482880 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogP6) / ((1 : Rat) - (q11EdgeS005G031082P05LogY ^ 2))))) + ((q11EdgeS005G031082P05LogUp - q11EdgeS005G031082P05LogDown) / q11EdgeS005G031082P05LogDown)) + ((q11EdgeS005G031082P05LogK : Rat) * L2.hi))) = N3.frac (57304632092) 1099511627776 := root129_rup_cert (57304632092 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G031082P05LogPositive.lo = N3.frac (28652316045) (549755813888) := by simp only [q11EdgeS005G031082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G031082P05LogPositive.hi = N3.frac (14326158023) (274877906944) := by simp only [q11EdgeS005G031082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (57304632090 : Int) * 549755813888 = (28652316045 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogP6) / ((1 : Rat) - (q11EdgeS005G031082P05LogY ^ 2))))) + ((q11EdgeS005G031082P05LogK : Rat) * L2.lo))) = q11EdgeS005G031082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (57304632092 : Int) * 274877906944 = (14326158023 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P05LogY * q11EdgeS005G031082P05LogP6) / ((1 : Rat) - (q11EdgeS005G031082P05LogY ^ 2))))) + ((q11EdgeS005G031082P05LogUp - q11EdgeS005G031082P05LogDown) / q11EdgeS005G031082P05LogDown)) + ((q11EdgeS005G031082P05LogK : Rat) * L2.hi))) = q11EdgeS005G031082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G031082P05LogValue : QI := ⟨((28652316045 : Rat) / 549755813888), ((14326158023 : Rat) / 274877906944)⟩
theorem q11EdgeS005G031082P05LogValue_exact : logI q11EdgeS005G031082P05LogArgument = q11EdgeS005G031082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082P05LogArgument q11EdgeS005G031082P05LogK q11EdgeS005G031082P05LogPositive q11EdgeS005G031082P05LogValue q11EdgeS005G031082P05LogK_exact q11EdgeS005G031082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P05LogArgument = N3.frac (54603306408133369716164197085170587487049) (51830365214511785395607469671202006250000) := by simp only [q11EdgeS005G031082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830365214511785395607469671202006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830365214511785395607469671202006250000 < (54603306408133369716164197085170587487049 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P05LogPositive.lo = N3.frac (28652316045) (549755813888) := by simp only [q11EdgeS005G031082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082P05LogPositive.hi = N3.frac (14326158023) (274877906944) := by simp only [q11EdgeS005G031082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082P05LogValue.lo = N3.frac (28652316045) (549755813888) := by simp only [q11EdgeS005G031082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082P05LogValue.hi = N3.frac (14326158023) (274877906944) := by simp only [q11EdgeS005G031082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (28652316045 : Int) * 549755813888 = (28652316045 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P05LogPositive.lo = q11EdgeS005G031082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (14326158023 : Int) * 274877906944 = (14326158023 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082P05LogPositive.hi = q11EdgeS005G031082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082P05AtanMagnitude : Rat := ((208433138807186945507 : Rat) / 105635851182812500000)
def q11EdgeS005G031082P05AtanReduced : Rat := ((105635851182812500000 : Rat) / 208433138807186945507)
def q11EdgeS005G031082P05AtanRatio : Rat := ((2838563558438054493 : Rat) / 522502128797186391014)
def q11EdgeS005G031082P05AtanDown : Rat := ((5973245785 : Rat) / 1099511627776)
def q11EdgeS005G031082P05AtanUp : Rat := ((2986622893 : Rat) / 549755813888)
def q11EdgeS005G031082P05AtanIndex : Nat := 2
theorem q11EdgeS005G031082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082P05AtanArgument = q11EdgeS005G031082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082P05AtanArgument = N3.frac (-208433138807186945507) (105635851182812500000) := by simp only [q11EdgeS005G031082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (105635851182812500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-208433138807186945507 : Int) * 1 < (0 : Int) * 105635851182812500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G031082P05AtanArgument) = N3.frac (208433138807186945507) (105635851182812500000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-208433138807186945507) (105635851182812500000))
  have hBridge8 : q11EdgeS005G031082P05AtanMagnitude = N3.frac (208433138807186945507) (105635851182812500000) := by simp only [q11EdgeS005G031082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (208433138807186945507 : Int) * 105635851182812500000 = (208433138807186945507 : Int) * 105635851182812500000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G031082P05AtanArgument) = q11EdgeS005G031082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G031082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082P05AtanMagnitude = q11EdgeS005G031082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G031082P05AtanMagnitude = N3.frac (208433138807186945507) (105635851182812500000) := by simp only [q11EdgeS005G031082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (105635851182812500000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 105635851182812500000 < (208433138807186945507 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G031082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (105635851182812500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (208433138807186945507 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (208433138807186945507 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 105635851182812500000 * (208433138807186945507 : Int) = (105635851182812500000 : Int) * 1 * (208433138807186945507 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G031082P05AtanMagnitude) = N3.frac (105635851182812500000) (208433138807186945507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G031082P05AtanReduced = N3.frac (105635851182812500000) (208433138807186945507) := by simp only [q11EdgeS005G031082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (208433138807186945507 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (208433138807186945507 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (105635851182812500000 : Int) * 208433138807186945507 = (105635851182812500000 : Int) * 208433138807186945507 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G031082P05AtanMagnitude) = q11EdgeS005G031082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G031082P05AtanIndex_exact : atIdx q11EdgeS005G031082P05AtanReduced = q11EdgeS005G031082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G031082P05AtanReduced = N3.frac (105635851182812500000) (208433138807186945507) := by simp only [q11EdgeS005G031082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (208433138807186945507 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 208433138807186945507 ≤ (105635851182812500000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (208433138807186945507 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 208433138807186945507 ≤ (105635851182812500000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (208433138807186945507 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (105635851182812500000 : Int) * 8 < (5 : Int) * 208433138807186945507 := by decide +kernel
  have hBridge37 : q11EdgeS005G031082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G031082P05AtanIndex]
theorem q11EdgeS005G031082P05AtanRatio_exact : (q11EdgeS005G031082P05AtanReduced - (q11EdgeS005G031082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082P05AtanReduced * ((q11EdgeS005G031082P05AtanIndex : Rat) / 4)) = q11EdgeS005G031082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G031082P05AtanReduced = N3.frac (105635851182812500000) (208433138807186945507) := by simp only [q11EdgeS005G031082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G031082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G031082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G031082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (208433138807186945507 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (416866277614373891014 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((105635851182812500000 : Int) * 2 - (1 : Int) * 208433138807186945507) * (416866277614373891014 : Int) = (2838563558438054493 : Int) * 208433138807186945507 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P05AtanReduced - ((q11EdgeS005G031082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2838563558438054493) (416866277614373891014) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (208433138807186945507 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (208433138807186945507 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (105635851182812500000 : Int) * (1 : Int) * (208433138807186945507 : Int) = (52817925591406250000 : Int) * 208433138807186945507 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P05AtanReduced * ((q11EdgeS005G031082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (52817925591406250000) (208433138807186945507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (208433138807186945507 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (208433138807186945507 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 208433138807186945507 + (52817925591406250000 : Int) * 1) * (208433138807186945507 : Int) = (261251064398593195507 : Int) * 1 * 208433138807186945507 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082P05AtanReduced * ((q11EdgeS005G031082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (261251064398593195507) (208433138807186945507) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (416866277614373891014 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (208433138807186945507 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (522502128797186391014 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (261251064398593195507 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2838563558438054493 : Int) * 208433138807186945507 * (522502128797186391014 : Int) = (2838563558438054493 : Int) * 416866277614373891014 * (261251064398593195507 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082P05AtanReduced - ((q11EdgeS005G031082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P05AtanReduced * ((q11EdgeS005G031082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2838563558438054493) (522502128797186391014) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082P05AtanRatio = N3.frac (2838563558438054493) (522502128797186391014) := by simp only [q11EdgeS005G031082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (522502128797186391014 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (522502128797186391014 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2838563558438054493 : Int) * 522502128797186391014 = (2838563558438054493 : Int) * 522502128797186391014 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082P05AtanReduced - ((q11EdgeS005G031082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P05AtanReduced * ((q11EdgeS005G031082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082P05AtanDown_exact : rdn q11EdgeS005G031082P05AtanRatio = q11EdgeS005G031082P05AtanDown := by
  have hBridge1 : q11EdgeS005G031082P05AtanRatio = N3.frac (2838563558438054493) (522502128797186391014) := by simp only [q11EdgeS005G031082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (522502128797186391014 : Nat) := by decide +kernel
  have hInt3 : (5973245785 : Int) * 522502128797186391014 ≤ (2838563558438054493 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2838563558438054493 : Int) * 1099511627776 < ((5973245785 : Int)+1) * 522502128797186391014 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082P05AtanRatio) = N3.frac (5973245785) 1099511627776 := root129_rdn_cert (5973245785 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5973245785 : Int) * 1099511627776 = (5973245785 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082P05AtanRatio) = q11EdgeS005G031082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082P05AtanUp_exact : rup q11EdgeS005G031082P05AtanRatio = q11EdgeS005G031082P05AtanUp := by
  have hBridge1 : q11EdgeS005G031082P05AtanRatio = N3.frac (2838563558438054493) (522502128797186391014) := by simp only [q11EdgeS005G031082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (522502128797186391014 : Nat) := by decide +kernel
  have hInt3 : ((5973245786 : Int)-1) * 522502128797186391014 < (2838563558438054493 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2838563558438054493 : Int) * 1099511627776 ≤ (5973245786 : Int) * 522502128797186391014 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082P05AtanRatio) = N3.frac (5973245786) 1099511627776 := root129_rup_cert (5973245786 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P05AtanUp = N3.frac (2986622893) (549755813888) := by simp only [q11EdgeS005G031082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5973245786 : Int) * 549755813888 = (2986622893 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082P05AtanRatio) = q11EdgeS005G031082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082P05AtanH0 : Rat := ((1789481561015130814058907258762181354617672317196982149147614307486555271541054853756061247722166462835016734400576691412593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G031082P05AtanH1 : Rat := ((493404268066992373523698056874412404832466163178750592105576262581281499332895616875494622678726271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G031082P05AtanH2 : Rat := ((1224399204268809679746441221518097504458031953162139546865115721428560935893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G031082P05AtanH3 : Rat := ((144685340852685916018513811509333593346978772712799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G031082P05AtanH4 : Rat := ((13297862898774048739371911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G031082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P05AtanP1 : Rat := ((35679665208020266225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G031082P05AtanP2 : Rat := ((1273038509356411867510060410319875750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G031082P05AtanP3 : Rat := ((45421587810753950665781289660167904044496831678934210140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G031082P05AtanP4 : Rat := ((1620627046304395145936855113809094532791759225402245346878011008337907187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G031082P05AtanP5 : Rat := ((57823430439203576458328782259627694697162002460545350778691088414140057817961704624973908681640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G031082P05AtanP6 : Rat := ((2063120639250031868840954062715155075744826818808094336887936100771229794969932485577306078443415418024346582275390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G031082P05AtanH6_exact : hsum (-q11EdgeS005G031082P05AtanDown ^ 2) 6 0 = q11EdgeS005G031082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge8 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (-35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082P05AtanH5_exact : hsum (-q11EdgeS005G031082P05AtanDown ^ 2) 5 1 = q11EdgeS005G031082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge8 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (-35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-35679665208020266225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH6)) = q11EdgeS005G031082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P05AtanDown ^ 2) 5 0 q11EdgeS005G031082P05AtanH6 q11EdgeS005G031082P05AtanH5 q11EdgeS005G031082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f413e0d37f0f19e7 : q11EdgeS005G031082P05AtanH4 = N3.frac (13297862898774048739371911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanH4_exact : hsum (-q11EdgeS005G031082P05AtanDown ^ 2) 4 2 = q11EdgeS005G031082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge8 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (-35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P05AtanH4 = N3.frac (13297862898774048739371911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f413e0d37f0f19e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-35679665208020266225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-35679665208020266225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH5) = N3.frac (-35679665208020266225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-35679665208020266225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297862898774048739371911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH5)) = N3.frac (13297862898774048739371911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297862898774048739371911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297862898774048739371911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH5)) = q11EdgeS005G031082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P05AtanDown ^ 2) 4 1 q11EdgeS005G031082P05AtanH5 q11EdgeS005G031082P05AtanH4 q11EdgeS005G031082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bbd52902be10362f : q11EdgeS005G031082P05AtanH3 = N3.frac (144685340852685916018513811509333593346978772712799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanH3_exact : hsum (-q11EdgeS005G031082P05AtanDown ^ 2) 3 3 = q11EdgeS005G031082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge8 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (-35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P05AtanH3 = N3.frac (144685340852685916018513811509333593346978772712799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bbd52902be10362f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P05AtanH4 = N3.frac (13297862898774048739371911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f413e0d37f0f19e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-35679665208020266225 : Int) * (13297862898774048739371911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-474463296210411950140989939775085565507005975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH4) = N3.frac (-474463296210411950140989939775085565507005975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-474463296210411950140989939775085565507005975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144685340852685916018513811509333593346978772712799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH4)) = N3.frac (144685340852685916018513811509333593346978772712799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144685340852685916018513811509333593346978772712799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144685340852685916018513811509333593346978772712799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH4)) = q11EdgeS005G031082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P05AtanDown ^ 2) 3 2 q11EdgeS005G031082P05AtanH4 q11EdgeS005G031082P05AtanH3 q11EdgeS005G031082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_93c80f6335535fa6 : q11EdgeS005G031082P05AtanH2 = N3.frac (1224399204268809679746441221518097504458031953162139546865115721428560935893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanH2_exact : hsum (-q11EdgeS005G031082P05AtanDown ^ 2) 2 4 = q11EdgeS005G031082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge8 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (-35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P05AtanH2 = N3.frac (1224399204268809679746441221518097504458031953162139546865115721428560935893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_93c80f6335535fa6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P05AtanH3 = N3.frac (144685340852685916018513811509333593346978772712799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bbd52902be10362f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-35679665208020266225 : Int) * (144685340852685916018513811509333593346978772712799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-5162324522132130956789299349005402082877474532878222631475213444913775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH3) = N3.frac (-5162324522132130956789299349005402082877474532878222631475213444913775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-5162324522132130956789299349005402082877474532878222631475213444913775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224399204268809679746441221518097504458031953162139546865115721428560935893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH3)) = N3.frac (1224399204268809679746441221518097504458031953162139546865115721428560935893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224399204268809679746441221518097504458031953162139546865115721428560935893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224399204268809679746441221518097504458031953162139546865115721428560935893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH3)) = q11EdgeS005G031082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P05AtanDown ^ 2) 2 3 q11EdgeS005G031082P05AtanH3 q11EdgeS005G031082P05AtanH2 q11EdgeS005G031082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_291b218e6e9fd940 : q11EdgeS005G031082P05AtanH1 = N3.frac (493404268066992373523698056874412404832466163178750592105576262581281499332895616875494622678726271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanH1_exact : hsum (-q11EdgeS005G031082P05AtanDown ^ 2) 1 5 = q11EdgeS005G031082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge8 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (-35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P05AtanH1 = N3.frac (493404268066992373523698056874412404832466163178750592105576262581281499332895616875494622678726271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_291b218e6e9fd940
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P05AtanH2 = N3.frac (1224399204268809679746441221518097504458031953162139546865115721428560935893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_93c80f6335535fa6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-35679665208020266225 : Int) * (1224399204268809679746441221518097504458031953162139546865115721428560935893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-8737230737855509551957250754133640758581485636197752190348825651257322432350179809619403622785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH2) = N3.frac (-8737230737855509551957250754133640758581485636197752190348825651257322432350179809619403622785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-8737230737855509551957250754133640758581485636197752190348825651257322432350179809619403622785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493404268066992373523698056874412404832466163178750592105576262581281499332895616875494622678726271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH2)) = N3.frac (493404268066992373523698056874412404832466163178750592105576262581281499332895616875494622678726271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493404268066992373523698056874412404832466163178750592105576262581281499332895616875494622678726271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493404268066992373523698056874412404832466163178750592105576262581281499332895616875494622678726271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH2)) = q11EdgeS005G031082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P05AtanDown ^ 2) 1 4 q11EdgeS005G031082P05AtanH2 q11EdgeS005G031082P05AtanH1 q11EdgeS005G031082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_272d8a8d1c96d027 : q11EdgeS005G031082P05AtanH0 = N3.frac (1789481561015130814058907258762181354617672317196982149147614307486555271541054853756061247722166462835016734400576691412593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanH0_exact : hsum (-q11EdgeS005G031082P05AtanDown ^ 2) 0 6 = q11EdgeS005G031082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge8 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (-35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P05AtanH0 = N3.frac (1789481561015130814058907258762181354617672317196982149147614307486555271541054853756061247722166462835016734400576691412593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_272d8a8d1c96d027
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P05AtanH1 = N3.frac (493404268066992373523698056874412404832466163178750592105576262581281499332895616875494622678726271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_291b218e6e9fd940
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-35679665208020266225 : Int) * (493404268066992373523698056874412404832466163178750592105576262581281499332895616875494622678726271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-17604499096838572644727435905874292813797233669745244032626596113530516616094122282982100969054350064163776537321496975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH1) = N3.frac (-17604499096838572644727435905874292813797233669745244032626596113530516616094122282982100969054350064163776537321496975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-17604499096838572644727435905874292813797233669745244032626596113530516616094122282982100969054350064163776537321496975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789481561015130814058907258762181354617672317196982149147614307486555271541054853756061247722166462835016734400576691412593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH1)) = N3.frac (1789481561015130814058907258762181354617672317196982149147614307486555271541054853756061247722166462835016734400576691412593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789481561015130814058907258762181354617672317196982149147614307486555271541054853756061247722166462835016734400576691412593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789481561015130814058907258762181354617672317196982149147614307486555271541054853756061247722166462835016734400576691412593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P05AtanDown ^ 2)) * q11EdgeS005G031082P05AtanH1)) = q11EdgeS005G031082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P05AtanDown ^ 2) 0 5 q11EdgeS005G031082P05AtanH1 q11EdgeS005G031082P05AtanH0 q11EdgeS005G031082P05AtanH1_exact hBridge33
theorem q11EdgeS005G031082P05AtanP0_exact : (q11EdgeS005G031082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G031082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_473d4fbb496942af : q11EdgeS005G031082P05AtanP1 = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanP1_exact : (q11EdgeS005G031082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G031082P05AtanP1 = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_473d4fbb496942af
  have hBridge2 : q11EdgeS005G031082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge10 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (35679665208020266225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P05AtanP0 * (q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35679665208020266225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (35679665208020266225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P05AtanP0 * (q11EdgeS005G031082P05AtanDown ^ 2)) = q11EdgeS005G031082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P05AtanDown ^ 2) 0 q11EdgeS005G031082P05AtanP0 q11EdgeS005G031082P05AtanP1 q11EdgeS005G031082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9fffc7e0ba4703aa : q11EdgeS005G031082P05AtanP2 = N3.frac (1273038509356411867510060410319875750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanP2_exact : (q11EdgeS005G031082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G031082P05AtanP2 = N3.frac (1273038509356411867510060410319875750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9fffc7e0ba4703aa
  have hBridge2 : q11EdgeS005G031082P05AtanP1 = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_473d4fbb496942af
  have hBridge3 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge10 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35679665208020266225 : Int) * (35679665208020266225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1273038509356411867510060410319875750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P05AtanP1 * (q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (1273038509356411867510060410319875750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1273038509356411867510060410319875750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1273038509356411867510060410319875750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P05AtanP1 * (q11EdgeS005G031082P05AtanDown ^ 2)) = q11EdgeS005G031082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P05AtanDown ^ 2) 1 q11EdgeS005G031082P05AtanP1 q11EdgeS005G031082P05AtanP2 q11EdgeS005G031082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c76f2faa1a66888 : q11EdgeS005G031082P05AtanP3 = N3.frac (45421587810753950665781289660167904044496831678934210140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanP3_exact : (q11EdgeS005G031082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G031082P05AtanP3 = N3.frac (45421587810753950665781289660167904044496831678934210140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c76f2faa1a66888
  have hBridge2 : q11EdgeS005G031082P05AtanP2 = N3.frac (1273038509356411867510060410319875750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9fffc7e0ba4703aa
  have hBridge3 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge10 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1273038509356411867510060410319875750625 : Int) * (35679665208020266225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (45421587810753950665781289660167904044496831678934210140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P05AtanP2 * (q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (45421587810753950665781289660167904044496831678934210140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45421587810753950665781289660167904044496831678934210140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (45421587810753950665781289660167904044496831678934210140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P05AtanP2 * (q11EdgeS005G031082P05AtanDown ^ 2)) = q11EdgeS005G031082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P05AtanDown ^ 2) 2 q11EdgeS005G031082P05AtanP2 q11EdgeS005G031082P05AtanP3 q11EdgeS005G031082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_10624fa07adaad69 : q11EdgeS005G031082P05AtanP4 = N3.frac (1620627046304395145936855113809094532791759225402245346878011008337907187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanP4_exact : (q11EdgeS005G031082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G031082P05AtanP4 = N3.frac (1620627046304395145936855113809094532791759225402245346878011008337907187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_10624fa07adaad69
  have hBridge2 : q11EdgeS005G031082P05AtanP3 = N3.frac (45421587810753950665781289660167904044496831678934210140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c76f2faa1a66888
  have hBridge3 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge10 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45421587810753950665781289660167904044496831678934210140625 : Int) * (35679665208020266225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1620627046304395145936855113809094532791759225402245346878011008337907187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P05AtanP3 * (q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (1620627046304395145936855113809094532791759225402245346878011008337907187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1620627046304395145936855113809094532791759225402245346878011008337907187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1620627046304395145936855113809094532791759225402245346878011008337907187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P05AtanP3 * (q11EdgeS005G031082P05AtanDown ^ 2)) = q11EdgeS005G031082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P05AtanDown ^ 2) 3 q11EdgeS005G031082P05AtanP3 q11EdgeS005G031082P05AtanP4 q11EdgeS005G031082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f6969856c3df7f40 : q11EdgeS005G031082P05AtanP5 = N3.frac (57823430439203576458328782259627694697162002460545350778691088414140057817961704624973908681640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanP5_exact : (q11EdgeS005G031082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G031082P05AtanP5 = N3.frac (57823430439203576458328782259627694697162002460545350778691088414140057817961704624973908681640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f6969856c3df7f40
  have hBridge2 : q11EdgeS005G031082P05AtanP4 = N3.frac (1620627046304395145936855113809094532791759225402245346878011008337907187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_10624fa07adaad69
  have hBridge3 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge10 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1620627046304395145936855113809094532791759225402245346878011008337907187890625 : Int) * (35679665208020266225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (57823430439203576458328782259627694697162002460545350778691088414140057817961704624973908681640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P05AtanP4 * (q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (57823430439203576458328782259627694697162002460545350778691088414140057817961704624973908681640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57823430439203576458328782259627694697162002460545350778691088414140057817961704624973908681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (57823430439203576458328782259627694697162002460545350778691088414140057817961704624973908681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P05AtanP4 * (q11EdgeS005G031082P05AtanDown ^ 2)) = q11EdgeS005G031082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P05AtanDown ^ 2) 4 q11EdgeS005G031082P05AtanP4 q11EdgeS005G031082P05AtanP5 q11EdgeS005G031082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_55079ba6eb39dfbf : q11EdgeS005G031082P05AtanP6 = N3.frac (2063120639250031868840954062715155075744826818808094336887936100771229794969932485577306078443415418024346582275390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanP6_exact : (q11EdgeS005G031082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G031082P05AtanP6 = N3.frac (2063120639250031868840954062715155075744826818808094336887936100771229794969932485577306078443415418024346582275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_55079ba6eb39dfbf
  have hBridge2 : q11EdgeS005G031082P05AtanP5 = N3.frac (57823430439203576458328782259627694697162002460545350778691088414140057817961704624973908681640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f6969856c3df7f40
  have hBridge3 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5973245785 : Int) * (5973245785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35679665208020266225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P05AtanDown ^ 2) = (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanDown) := pow_two q11EdgeS005G031082P05AtanDown
  have hBridge10 : (q11EdgeS005G031082P05AtanDown ^ 2) = N3.frac (35679665208020266225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57823430439203576458328782259627694697162002460545350778691088414140057817961704624973908681640625 : Int) * (35679665208020266225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2063120639250031868840954062715155075744826818808094336887936100771229794969932485577306078443415418024346582275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P05AtanP5 * (q11EdgeS005G031082P05AtanDown ^ 2)) = N3.frac (2063120639250031868840954062715155075744826818808094336887936100771229794969932485577306078443415418024346582275390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2063120639250031868840954062715155075744826818808094336887936100771229794969932485577306078443415418024346582275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2063120639250031868840954062715155075744826818808094336887936100771229794969932485577306078443415418024346582275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P05AtanP5 * (q11EdgeS005G031082P05AtanDown ^ 2)) = q11EdgeS005G031082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P05AtanDown ^ 2) 5 q11EdgeS005G031082P05AtanP5 q11EdgeS005G031082P05AtanP6 q11EdgeS005G031082P05AtanP5_exact hBridge19
def q11EdgeS005G031082P05AtanSeries : QI := ⟨((12922224033609848371091047661841871695085306131673863724764629193671012069368620427373347108985549407273883716514834227108205447909019714287100849825671648255 : Rat) / (693 * 2 ^ 520)), ((12922224035773220116460030279503196110256017087129525602479285665568284884540277334319579513202427836711483721897515407225938434676416436235809708879356521473 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS005G031082P05AtanShifted : QI := ⟨((532044752572341549384372948109893146854642509851625725359335476210054853401012297077671206455823470899235401855261305111311021126413131073357049540220386291944220329404560651 : Rat) / (330448150634765625 * 2 ^ 520)), ((106408950514674625084141171634812852229492110100049396306636774864985073476711900647791514308787085523106707419627841159840917275997552442170281866575989746401067967706137137 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS005G031082P05AtanPositive : QI := ⟨((249919864538563789223135268793885585569422240883518704583944491699209036587668124776956269501980412192072936057262206446470301423382941333323622317710394009652546182019186127 : Rat) / (66089630126953125 * 2 ^ 520)), ((1249599322693850522157680403261779107929727096215968594624786188955685306668667632341294264400285116342998080964143561872508983550740335627135940278177278931788742093270649589 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G031082P05AtanValue : QI := ⟨((-605674850935 : Rat) / 549755813888), ((-302837425467 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_eb760f76e17f8ef0 : q11EdgeS005G031082P05AtanSeries.lo = N3.frac (12922224033609848371091047661841871695085306131673863724764629193671012069368620427373347108985549407273883716514834227108205447909019714287100849825671648255) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bf08ce2b3ad429d : q11EdgeS005G031082P05AtanSeries.hi = N3.frac (12922224035773220116460030279503196110256017087129525602479285665568284884540277334319579513202427836711483721897515407225938434676416436235809708879356521473) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanSeries_exact : atser q11EdgeS005G031082P05AtanRatio = q11EdgeS005G031082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082P05AtanRatio q11EdgeS005G031082P05AtanDown q11EdgeS005G031082P05AtanUp q11EdgeS005G031082P05AtanH0 q11EdgeS005G031082P05AtanP6 q11EdgeS005G031082P05AtanSeries
    q11EdgeS005G031082P05AtanDown_exact q11EdgeS005G031082P05AtanUp_exact q11EdgeS005G031082P05AtanH0_exact q11EdgeS005G031082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P05AtanDown = N3.frac (5973245785) (1099511627776) := by simp only [q11EdgeS005G031082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P05AtanUp = N3.frac (2986622893) (549755813888) := by simp only [q11EdgeS005G031082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P05AtanH0 = N3.frac (1789481561015130814058907258762181354617672317196982149147614307486555271541054853756061247722166462835016734400576691412593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_272d8a8d1c96d027
  have hBridge7 : q11EdgeS005G031082P05AtanP6 = N3.frac (2063120639250031868840954062715155075744826818808094336887936100771229794969932485577306078443415418024346582275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_55079ba6eb39dfbf
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5973245785 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G031082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (5973245785 : Int) * (1789481561015130814058907258762181354617672317196982149147614307486555271541054853756061247722166462835016734400576691412593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (10689013191668850456300986525107104093875601455208056637116228504999760219902136359652184266158271675197622859162709223549516833170505 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanH0) = N3.frac (10689013191668850456300986525107104093875601455208056637116228504999760219902136359652184266158271675197622859162709223549516833170505) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5973245785 : Int) * (2063120639250031868840954062715155075744826818808094336887936100771229794969932485577306078443415418024346582275390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12323526662346758421669901690491925711814142531000408221698234331281083622070563421209216824717010506717941249955632760009765625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanP6) = N3.frac (12323526662346758421669901690491925711814142531000408221698234331281083622070563421209216824717010506717941249955632760009765625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (12323526662346758421669901690491925711814142531000408221698234331281083622070563421209216824717010506717941249955632760009765625 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (947963589411289109359223206960917362447241733153877555515248794713929509390043340093016678824385423593687788458125596923828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanP6) / (13 : Rat)) = N3.frac (947963589411289109359223206960917362447241733153877555515248794713929509390043340093016678824385423593687788458125596923828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((10689013191668850456300986525107104093875601455208056637116228504999760219902136359652184266158271675197622859162709223549516833170505 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (947963589411289109359223206960917362447241733153877555515248794713929509390043340093016678824385423593687788458125596923828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (12922224033609848371091047661841871695085306131673863724764629193671012069368620427373347108985549407273883716514834227108205447909019714287100849825671648255 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanH0) - ((q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanP6) / (13 : Rat))) = N3.frac (12922224033609848371091047661841871695085306131673863724764629193671012069368620427373347108985549407273883716514834227108205447909019714287100849825671648255) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((10689013191668850456300986525107104093875601455208056637116228504999760219902136359652184266158271675197622859162709223549516833170505 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (947963589411289109359223206960917362447241733153877555515248794713929509390043340093016678824385423593687788458125596923828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (12922224033609848371091047663155749230009352837245747089612460658022889111519894719317481938459055707288483785883755343958803645009870989090062927162097429505 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanH0) + ((q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanP6) / (13 : Rat))) = N3.frac (12922224033609848371091047663155749230009352837245747089612460658022889111519894719317481938459055707288483785883755343958803645009870989090062927162097429505) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2986622893 : Int) * 1099511627776 - (5973245785 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082P05AtanUp - q11EdgeS005G031082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((12922224033609848371091047663155749230009352837245747089612460658022889111519894719317481938459055707288483785883755343958803645009870989090062927162097429505 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (12922224035773220116460030279503196110256017087129525602479285665568284884540277334319579513202427836711483721897515407225938434676416436235809708879356521473 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanH0) + ((q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P05AtanUp - q11EdgeS005G031082P05AtanDown)) = N3.frac (12922224035773220116460030279503196110256017087129525602479285665568284884540277334319579513202427836711483721897515407225938434676416436235809708879356521473) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G031082P05AtanSeries.lo = N3.frac (12922224033609848371091047661841871695085306131673863724764629193671012069368620427373347108985549407273883716514834227108205447909019714287100849825671648255) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb760f76e17f8ef0
  have hBridge52 : q11EdgeS005G031082P05AtanSeries.hi = N3.frac (12922224035773220116460030279503196110256017087129525602479285665568284884540277334319579513202427836711483721897515407225938434676416436235809708879356521473) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bf08ce2b3ad429d
  have hInt53 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (12922224033609848371091047661841871695085306131673863724764629193671012069368620427373347108985549407273883716514834227108205447909019714287100849825671648255 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (12922224033609848371091047661841871695085306131673863724764629193671012069368620427373347108985549407273883716514834227108205447909019714287100849825671648255 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanH0) - ((q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanP6) / (13 : Rat))) = q11EdgeS005G031082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (12922224035773220116460030279503196110256017087129525602479285665568284884540277334319579513202427836711483721897515407225938434676416436235809708879356521473 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (12922224035773220116460030279503196110256017087129525602479285665568284884540277334319579513202427836711483721897515407225938434676416436235809708879356521473 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanH0) + ((q11EdgeS005G031082P05AtanDown * q11EdgeS005G031082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P05AtanUp - q11EdgeS005G031082P05AtanDown)) = q11EdgeS005G031082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ef46208cea85deca : q11EdgeS005G031082P05AtanShifted.lo = N3.frac (532044752572341549384372948109893146854642509851625725359335476210054853401012297077671206455823470899235401855261305111311021126413131073357049540220386291944220329404560651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3d52d673678331d : q11EdgeS005G031082P05AtanShifted.hi = N3.frac (106408950514674625084141171634812852229492110100049396306636774864985073476711900647791514308787085523106707419627841159840917275997552442170281866575989746401067967706137137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanShifted_exact : atanS q11EdgeS005G031082P05AtanReduced = q11EdgeS005G031082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082P05AtanReduced q11EdgeS005G031082P05AtanRatio q11EdgeS005G031082P05AtanIndex q11EdgeS005G031082P05AtanSeries q11EdgeS005G031082P05AtanShifted
    q11EdgeS005G031082P05AtanIndex_exact q11EdgeS005G031082P05AtanRatio_exact q11EdgeS005G031082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P05AtanSeries.lo = N3.frac (12922224033609848371091047661841871695085306131673863724764629193671012069368620427373347108985549407273883716514834227108205447909019714287100849825671648255) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb760f76e17f8ef0
  have hBridge9 : q11EdgeS005G031082P05AtanSeries.hi = N3.frac (12922224035773220116460030279503196110256017087129525602479285665568284884540277334319579513202427836711483721897515407225938434676416436235809708879356521473) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bf08ce2b3ad429d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (12922224033609848371091047661841871695085306131673863724764629193671012069368620427373347108985549407273883716514834227108205447909019714287100849825671648255 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (532044752572341549384372948109893146854642509851625725359335476210054853401012297077671206455823470899235401855261305111311021126413131073357049540220386291944220329404560651 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G031082P05AtanSeries.lo) = N3.frac (532044752572341549384372948109893146854642509851625725359335476210054853401012297077671206455823470899235401855261305111311021126413131073357049540220386291944220329404560651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (12922224035773220116460030279503196110256017087129525602479285665568284884540277334319579513202427836711483721897515407225938434676416436235809708879356521473 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (106408950514674625084141171634812852229492110100049396306636774864985073476711900647791514308787085523106707419627841159840917275997552442170281866575989746401067967706137137 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G031082P05AtanSeries.hi) = N3.frac (106408950514674625084141171634812852229492110100049396306636774864985073476711900647791514308787085523106707419627841159840917275997552442170281866575989746401067967706137137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082P05AtanShifted.lo = N3.frac (532044752572341549384372948109893146854642509851625725359335476210054853401012297077671206455823470899235401855261305111311021126413131073357049540220386291944220329404560651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef46208cea85deca
  have hBridge21 : q11EdgeS005G031082P05AtanShifted.hi = N3.frac (106408950514674625084141171634812852229492110100049396306636774864985073476711900647791514308787085523106707419627841159840917275997552442170281866575989746401067967706137137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3d52d673678331d
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (532044752572341549384372948109893146854642509851625725359335476210054853401012297077671206455823470899235401855261305111311021126413131073357049540220386291944220329404560651 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (532044752572341549384372948109893146854642509851625725359335476210054853401012297077671206455823470899235401855261305111311021126413131073357049540220386291944220329404560651 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G031082P05AtanSeries.lo) = q11EdgeS005G031082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (106408950514674625084141171634812852229492110100049396306636774864985073476711900647791514308787085523106707419627841159840917275997552442170281866575989746401067967706137137 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (106408950514674625084141171634812852229492110100049396306636774864985073476711900647791514308787085523106707419627841159840917275997552442170281866575989746401067967706137137 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G031082P05AtanSeries.hi) = q11EdgeS005G031082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e028aa66bac09255 : q11EdgeS005G031082P05AtanPositive.lo = N3.frac (249919864538563789223135268793885585569422240883518704583944491699209036587668124776956269501980412192072936057262206446470301423382941333323622317710394009652546182019186127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ff6dd53cf97c47c : q11EdgeS005G031082P05AtanPositive.hi = N3.frac (1249599322693850522157680403261779107929727096215968594624786188955685306668667632341294264400285116342998080964143561872508983550740335627135940278177278931788742093270649589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P05AtanPositive_exact : atanP q11EdgeS005G031082P05AtanMagnitude = q11EdgeS005G031082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082P05AtanMagnitude q11EdgeS005G031082P05AtanReduced q11EdgeS005G031082P05AtanShifted q11EdgeS005G031082P05AtanPositive
    q11EdgeS005G031082P05AtanReduced_exact q11EdgeS005G031082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P05AtanMagnitude = N3.frac (208433138807186945507) (105635851182812500000) := by simp only [q11EdgeS005G031082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (105635851182812500000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 105635851182812500000 < (208433138807186945507 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G031082P05AtanShifted.lo = N3.frac (532044752572341549384372948109893146854642509851625725359335476210054853401012297077671206455823470899235401855261305111311021126413131073357049540220386291944220329404560651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef46208cea85deca
  have hBridge24 : q11EdgeS005G031082P05AtanShifted.hi = N3.frac (106408950514674625084141171634812852229492110100049396306636774864985073476711900647791514308787085523106707419627841159840917275997552442170281866575989746401067967706137137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3d52d673678331d
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) - (106408950514674625084141171634812852229492110100049396306636774864985073476711900647791514308787085523106707419627841159840917275997552442170281866575989746401067967706137137 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (249919864538563789223135268793885585569422240883518704583944491699209036587668124776956269501980412192072936057262206446470301423382941333323622317710394009652546182019186127 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P05AtanShifted.hi) = N3.frac (249919864538563789223135268793885585569422240883518704583944491699209036587668124776956269501980412192072936057262206446470301423382941333323622317710394009652546182019186127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (532044752572341549384372948109893146854642509851625725359335476210054853401012297077671206455823470899235401855261305111311021126413131073357049540220386291944220329404560651 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1249599322693850522157680403261779107929727096215968594624786188955685306668667632341294264400285116342998080964143561872508983550740335627135940278177278931788742093270649589 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P05AtanShifted.lo) = N3.frac (1249599322693850522157680403261779107929727096215968594624786188955685306668667632341294264400285116342998080964143561872508983550740335627135940278177278931788742093270649589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082P05AtanPositive.lo = N3.frac (249919864538563789223135268793885585569422240883518704583944491699209036587668124776956269501980412192072936057262206446470301423382941333323622317710394009652546182019186127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e028aa66bac09255
  have hBridge46 : q11EdgeS005G031082P05AtanPositive.hi = N3.frac (1249599322693850522157680403261779107929727096215968594624786188955685306668667632341294264400285116342998080964143561872508983550740335627135940278177278931788742093270649589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ff6dd53cf97c47c
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (249919864538563789223135268793885585569422240883518704583944491699209036587668124776956269501980412192072936057262206446470301423382941333323622317710394009652546182019186127 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (249919864538563789223135268793885585569422240883518704583944491699209036587668124776956269501980412192072936057262206446470301423382941333323622317710394009652546182019186127 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P05AtanShifted.hi) = q11EdgeS005G031082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1249599322693850522157680403261779107929727096215968594624786188955685306668667632341294264400285116342998080964143561872508983550740335627135940278177278931788742093270649589 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1249599322693850522157680403261779107929727096215968594624786188955685306668667632341294264400285116342998080964143561872508983550740335627135940278177278931788742093270649589 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P05AtanShifted.lo) = q11EdgeS005G031082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082P05AtanValue_exact : atanI q11EdgeS005G031082P05AtanArgument = q11EdgeS005G031082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082P05AtanArgument q11EdgeS005G031082P05AtanMagnitude q11EdgeS005G031082P05AtanPositive q11EdgeS005G031082P05AtanValue
    q11EdgeS005G031082P05AtanMagnitude_exact q11EdgeS005G031082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P05AtanArgument = N3.frac (-208433138807186945507) (105635851182812500000) := by simp only [q11EdgeS005G031082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (105635851182812500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-208433138807186945507 : Int) * 1 < (0 : Int) * 105635851182812500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P05AtanPositive.lo = N3.frac (249919864538563789223135268793885585569422240883518704583944491699209036587668124776956269501980412192072936057262206446470301423382941333323622317710394009652546182019186127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e028aa66bac09255
  have hBridge10 : q11EdgeS005G031082P05AtanPositive.hi = N3.frac (1249599322693850522157680403261779107929727096215968594624786188955685306668667632341294264400285116342998080964143561872508983550740335627135940278177278931788742093270649589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ff6dd53cf97c47c
  have hBridge11 : (-q11EdgeS005G031082P05AtanPositive.hi) = N3.frac (-1249599322693850522157680403261779107929727096215968594624786188955685306668667632341294264400285116342998080964143561872508983550740335627135940278177278931788742093270649589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1249599322693850522157680403261779107929727096215968594624786188955685306668667632341294264400285116342998080964143561872508983550740335627135940278177278931788742093270649589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : (-1211349701870 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (-1249599322693850522157680403261779107929727096215968594624786188955685306668667632341294264400285116342998080964143561872508983550740335627135940278177278931788742093270649589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 337974506903879633449386720970273942053564841468134371415984892968815343815319386551114951476493610511481733706690981477225663349064342030869968349495789676538454673704615936 rfl
  have hInt14 : (-1249599322693850522157680403261779107929727096215968594624786188955685306668667632341294264400285116342998080964143561872508983550740335627135940278177278931788742093270649589 : Int) * 1099511627776 < ((-1211349701870 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 796255338732133524510183508980489164189501627485787578139975566076495016638900346715938135514432179941300502343508583127468116044084946662108366460222994323461545326295384063 rfl
  have hBridge15 : (rdn (-q11EdgeS005G031082P05AtanPositive.hi)) = N3.frac (-1211349701870) 1099511627776 := root129_rdn_cert (-1211349701870 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G031082P05AtanPositive.lo) = N3.frac (-249919864538563789223135268793885585569422240883518704583944491699209036587668124776956269501980412192072936057262206446470301423382941333323622317710394009652546182019186127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (249919864538563789223135268793885585569422240883518704583944491699209036587668124776956269501980412192072936057262206446470301423382941333323622317710394009652546182019186127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((-1211349701868 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (-249919864538563789223135268793885585569422240883518704583944491699209036587668124776956269501980412192072936057262206446470301423382941333323622317710394009652546182019186127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67594902877294611444496233978204037441552290945910896271569909563479861631626842439787849682635344161753184365961173520901745856375942347385617518450950425070679039512936447 rfl
  have hInt19 : (-249919864538563789223135268793885585569422240883518704583944491699209036587668124776956269501980412192072936057262206446470301423382941333323622317710394009652546182019186127 : Int) * 1099511627776 ≤ (-1211349701868 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 159251066249908020147417812011948583807061002844873493639622182245582210459217104213622767715549813928803262844078739400037010022253915391210049443492806374929320960487063552 rfl
  have hBridge20 : (rup (-q11EdgeS005G031082P05AtanPositive.lo)) = N3.frac (-1211349701868) 1099511627776 := root129_rup_cert (-1211349701868 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P05AtanValue.lo = N3.frac (-605674850935) (549755813888) := by simp only [q11EdgeS005G031082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G031082P05AtanValue.hi = N3.frac (-302837425467) (274877906944) := by simp only [q11EdgeS005G031082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1211349701870 : Int) * 549755813888 = (-605674850935 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G031082P05AtanPositive.hi)) = q11EdgeS005G031082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1211349701868 : Int) * 274877906944 = (-302837425467 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G031082P05AtanPositive.lo)) = q11EdgeS005G031082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G031082P05 : EV := ⟨⟨((418340621357 : Rat) / 1099511627776), ((26146288835 : Rat) / 68719476736)⟩, ⟨((28652316045 : Rat) / 1099511627776), ((14326158023 : Rat) / 549755813888)⟩, ⟨((-605674850935 : Rat) / 549755813888), ((-302837425467 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G031082P05AtU_exact : edge q11EdgeS005G031082P05U q11EdgeS005G031082Y = q11EdgeS005G031082P05 := by
  refine q11Edge082_exact q11EdgeS005G031082P05U q11EdgeS005G031082Y q11EdgeS005G031082P05LogArgument q11EdgeS005G031082P05AtanArgument q11EdgeS005G031082P05LogValue q11EdgeS005G031082P05AtanValue q11EdgeS005G031082P05
    q11EdgeS005G031082P05LogArgument_exact q11EdgeS005G031082P05AtanArgument_exact q11EdgeS005G031082P05LogValue_exact q11EdgeS005G031082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P05U = N3.frac (-208433138807186945507) (227662832308024722500) := by simp only [q11EdgeS005G031082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-208433138807186945507 : Int) * 1 < (0 : Int) * 227662832308024722500 := by decide +kernel
  have hBridge19 : q11EdgeS005G031082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082P05LogValue.lo = N3.frac (28652316045) (549755813888) := by simp only [q11EdgeS005G031082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082P05LogValue.hi = N3.frac (14326158023) (274877906944) := by simp only [q11EdgeS005G031082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (28652316045 : Int) * (1099511627776 : Int) = (28652316045 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.lo) = N3.frac (28652316045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (14326158023 : Int) * (549755813888 : Int) = (14326158023 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.hi) = N3.frac (14326158023) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082P05AtanValue.lo = N3.frac (-605674850935) (549755813888) := by simp only [q11EdgeS005G031082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082P05AtanValue.hi = N3.frac (-302837425467) (274877906944) := by simp only [q11EdgeS005G031082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((14326158023 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-535429655865 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.hi) - (1 : Rat)) = N3.frac (-535429655865) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25031793133509078566322569216000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-208433138807186945507 : Int) * (-535429655865 : Int) * (25031793133509078566322569216000 : Int) = (22320256756478776564306703589711 : Int) * 227662832308024722500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.hi) - (1 : Rat))) = N3.frac (22320256756478776564306703589711) (25031793133509078566322569216000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (-605674850935 : Int) * (6257948283377269641580642304 : Int) = (-3199048920927090218577734375 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082P05AtanValue.lo) = N3.frac (-3199048920927090218577734375) (6257948283377269641580642304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25031793133509078566322569216000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25031793133509078566322569216000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((22320256756478776564306703589711 : Int) * 6257948283377269641580642304 + (-3199048920927090218577734375 : Int) * 25031793133509078566322569216000) * (25031793133509078566322569216000 : Int) = (9524061072770415689995766089711 : Int) * 25031793133509078566322569216000 * 6257948283377269641580642304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P05AtanValue.lo)) = N3.frac (9524061072770415689995766089711) (25031793133509078566322569216000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((28652316045 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1070859311731 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1070859311731) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227662832308024722500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-208433138807186945507 : Int) * (-1070859311731 : Int) * (250317931335090785663225692160000 : Int) = (223202567564996198781874222842617 : Int) * 227662832308024722500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.lo) - (1 : Rat))) = N3.frac (223202567564996198781874222842617) (250317931335090785663225692160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3128974141688634820790321152 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (-302837425467 : Int) * (3128974141688634820790321152 : Int) = (-1599524460460904213009296875 : Int) * 91065132923209889 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082P05AtanValue.hi) = N3.frac (-1599524460460904213009296875) (3128974141688634820790321152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3128974141688634820790321152 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((223202567564996198781874222842617 : Int) * 3128974141688634820790321152 + (-1599524460460904213009296875 : Int) * 250317931335090785663225692160000) * (250317931335090785663225692160000 : Int) = (95240610728123861741130472842617 : Int) * 250317931335090785663225692160000 * 3128974141688634820790321152 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P05AtanValue.hi)) = N3.frac (95240610728123861741130472842617) (250317931335090785663225692160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25031793133509078566322569216000 : Nat) := by decide +kernel
  have hInt79 : (418340621357 : Int) * 25031793133509078566322569216000 ≤ (9524061072770415689995766089711 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (9524061072770415689995766089711 : Int) * 1099511627776 < ((418340621357 : Int)+1) * 25031793133509078566322569216000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P05AtanValue.lo))) = N3.frac (418340621357) 1099511627776 := root129_rdn_cert (418340621357 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (250317931335090785663225692160000 : Nat) := by decide +kernel
  have hInt83 : ((418340621360 : Int)-1) * 250317931335090785663225692160000 < (95240610728123861741130472842617 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (95240610728123861741130472842617 : Int) * 1099511627776 ≤ (418340621360 : Int) * 250317931335090785663225692160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P05AtanValue.hi))) = N3.frac (418340621360) 1099511627776 := root129_rup_cert (418340621360 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082P05.g.lo = N3.frac (418340621357) (1099511627776) := by simp only [q11EdgeS005G031082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (418340621357 : Int) * 1099511627776 = (418340621357 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P05AtanValue.lo))) = q11EdgeS005G031082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082P05.g.hi = N3.frac (26146288835) (68719476736) := by simp only [q11EdgeS005G031082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (418340621360 : Int) * 68719476736 = (26146288835 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P05AtanValue.hi))) = q11EdgeS005G031082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082P05.l.lo = N3.frac (28652316045) (1099511627776) := by simp only [q11EdgeS005G031082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (28652316045 : Int) * 1099511627776 = (28652316045 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.lo) = q11EdgeS005G031082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082P05.l.hi = N3.frac (14326158023) (549755813888) := by simp only [q11EdgeS005G031082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (14326158023 : Int) * 549755813888 = (14326158023 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P05LogValue.hi) = q11EdgeS005G031082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082P05.a.lo = N3.frac (-605674850935) (549755813888) := by simp only [q11EdgeS005G031082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-605674850935 : Int) * 549755813888 = (-605674850935 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082P05AtanValue.lo = q11EdgeS005G031082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082P05.a.hi = N3.frac (-302837425467) (274877906944) := by simp only [q11EdgeS005G031082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-302837425467 : Int) * 274877906944 = (-302837425467 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082P05AtanValue.hi = q11EdgeS005G031082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082P05_exact : edge (q11EdgeS005G031082X - pinnedEdge 5) q11EdgeS005G031082Y = q11EdgeS005G031082P05 := by
  rw [q11EdgeS005G031082P05U_exact]
  exact q11EdgeS005G031082P05AtU_exact

end Li2Lean.P0.Q11Data
end
