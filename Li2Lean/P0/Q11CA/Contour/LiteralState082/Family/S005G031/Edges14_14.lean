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

def q11EdgeS005G031082E0U : Rat := ((-18456321075330626639 : Rat) / 455325664616049445000)
def q11EdgeS005G031082E0LogArgument : Rat := ((44976368008104929679617414172824416436321 : Rat) / 207321460858047141582429878684808025000000)
def q11EdgeS005G031082E0AtanArgument : Rat := ((-18456321075330626639 : Rat) / 211271702365625000000)
theorem q11EdgeS005G031082E0U_exact : q11EdgeS005G031082X = q11EdgeS005G031082E0U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E0U = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-18456321075330626639 : Int) * 455325664616049445000 = (-18456321075330626639 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082X = q11EdgeS005G031082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G031082E0LogArgument_exact : q11EdgeS005G031082E0U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082E0LogArgument := by
  have hBridge1 : q11EdgeS005G031082E0U = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-18456321075330626639 : Int) * (-18456321075330626639 : Int) * (207321460858047141582429878684808025000000 : Int) = (340635787635693458435773547824416436321 : Int) * 455325664616049445000 * 455325664616049445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E0U * q11EdgeS005G031082E0U) = N3.frac (340635787635693458435773547824416436321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0U ^ 2) = (q11EdgeS005G031082E0U * q11EdgeS005G031082E0U) := pow_two q11EdgeS005G031082E0U
  have hBridge8 : (q11EdgeS005G031082E0U ^ 2) = N3.frac (340635787635693458435773547824416436321) (207321460858047141582429878684808025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42254340473125000 : Int) * (42254340473125000 : Int) * (8292858434321885663297195147392321 : Int) = (1785429288818769448847265625000000 : Int) * 91065132923209889 * 91065132923209889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G031082Y * q11EdgeS005G031082Y) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G031082Y ^ 2) = (q11EdgeS005G031082Y * q11EdgeS005G031082Y) := pow_two q11EdgeS005G031082Y
  have hBridge16 : (q11EdgeS005G031082Y ^ 2) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := hBridge15.trans hBridge14
  have hInt17 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((340635787635693458435773547824416436321 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 207321460858047141582429878684808025000000) * (207321460858047141582429878684808025000000 : Int) = (44976368008104929679617414172824416436321 : Int) * 207321460858047141582429878684808025000000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082E0U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (44976368008104929679617414172824416436321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082E0LogArgument = N3.frac (44976368008104929679617414172824416436321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44976368008104929679617414172824416436321 : Int) * 207321460858047141582429878684808025000000 = (44976368008104929679617414172824416436321 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082E0U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082E0AtanArgument_exact : q11EdgeS005G031082E0U / q11EdgeS005G031082Y = q11EdgeS005G031082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G031082E0U = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-18456321075330626639 : Int) * 91065132923209889 * (211271702365625000000 : Int) = (-18456321075330626639 : Int) * 455325664616049445000 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E0U / q11EdgeS005G031082Y) = N3.frac (-18456321075330626639) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082E0AtanArgument = N3.frac (-18456321075330626639) (211271702365625000000) := by simp only [q11EdgeS005G031082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-18456321075330626639 : Int) * 211271702365625000000 = (-18456321075330626639 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082E0U / q11EdgeS005G031082Y) = q11EdgeS005G031082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082E0LogK : Int := -2
def q11EdgeS005G031082E0LogDown : Rat := ((59632079809 : Rat) / 68719476736)
def q11EdgeS005G031082E0LogUp : Rat := ((954113276945 : Rat) / 1099511627776)
def q11EdgeS005G031082E0LogY : Rat := ((-9087396927 : Rat) / 128351556545)
theorem q11EdgeS005G031082E0LogK_exact : logRed q11EdgeS005G031082E0LogArgument = q11EdgeS005G031082E0LogK := by
  have hBridge1 : q11EdgeS005G031082E0LogArgument = N3.frac (44976368008104929679617414172824416436321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207321460858047141582429878684808025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (20958717820813800370513768534947345298081 : Int) * 44976368008104929679617414172824416436321 + (-4546789327962425562793871991862472154940 : Int) * 207321460858047141582429878684808025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082E0LogArgument.num = (44976368008104929679617414172824416436321 : Int) ∧ q11EdgeS005G031082E0LogArgument.den = (207321460858047141582429878684808025000000 : Nat) := N3.canonical hInt2 (20958717820813800370513768534947345298081) (-4546789327962425562793871991862472154940) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 44976368008104929679617414172824416436321 := by decide +kernel
  have hInt6 : (44976368008104929679617414172824416436321 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 44976368008104929679617414172824416436321 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 207321460858047141582429878684808025000000 := by decide +kernel
  have hInt9 : (207321460858047141582429878684808025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 207321460858047141582429878684808025000000 = 137 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44976368008104929679617414172824416436321 : Int) * 4 * (51830365214511785395607469671202006250000 : Int) = (44976368008104929679617414172824416436321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082E0LogArgument / pow2z (-2 : Int)) = N3.frac (44976368008104929679617414172824416436321) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (51830365214511785395607469671202006250000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (44976368008104929679617414172824416436321 : Int) * 3 ≤ (4 : Int) * 51830365214511785395607469671202006250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082E0LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (51830365214511785395607469671202006250000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 51830365214511785395607469671202006250000 ≤ (44976368008104929679617414172824416436321 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G031082E0LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (135 : Int) - 137 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082E0LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 44976368008104929679617414172824416436321 : Int) - (Nat.log2 207321460858047141582429878684808025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G031082E0LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G031082E0LogDown_exact : rdn (q11EdgeS005G031082E0LogArgument / pow2z q11EdgeS005G031082E0LogK) = q11EdgeS005G031082E0LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G031082E0LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G031082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G031082E0LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G031082E0LogArgument = N3.frac (44976368008104929679617414172824416436321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (44976368008104929679617414172824416436321 : Int) * 4 * (51830365214511785395607469671202006250000 : Int) = (44976368008104929679617414172824416436321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082E0LogArgument / pow2z q11EdgeS005G031082E0LogK) = N3.frac (44976368008104929679617414172824416436321) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (51830365214511785395607469671202006250000 : Nat) := by decide +kernel
  have hInt18 : (954113276944 : Int) * 51830365214511785395607469671202006250000 ≤ (44976368008104929679617414172824416436321 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (44976368008104929679617414172824416436321 : Int) * 1099511627776 < ((954113276944 : Int)+1) * 51830365214511785395607469671202006250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G031082E0LogArgument / pow2z q11EdgeS005G031082E0LogK)) = N3.frac (954113276944) 1099511627776 := root129_rdn_cert (954113276944 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082E0LogDown = N3.frac (59632079809) (68719476736) := by simp only [q11EdgeS005G031082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (954113276944 : Int) * 68719476736 = (59632079809 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G031082E0LogArgument / pow2z q11EdgeS005G031082E0LogK)) = q11EdgeS005G031082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G031082E0LogUp_exact : rup (q11EdgeS005G031082E0LogArgument / pow2z q11EdgeS005G031082E0LogK) = q11EdgeS005G031082E0LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G031082E0LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G031082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G031082E0LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G031082E0LogArgument = N3.frac (44976368008104929679617414172824416436321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51830365214511785395607469671202006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44976368008104929679617414172824416436321 : Int) * 4 * (51830365214511785395607469671202006250000 : Int) = (44976368008104929679617414172824416436321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082E0LogArgument / pow2z q11EdgeS005G031082E0LogK) = N3.frac (44976368008104929679617414172824416436321) (51830365214511785395607469671202006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (51830365214511785395607469671202006250000 : Nat) := by decide +kernel
  have hInt25 : ((954113276945 : Int)-1) * 51830365214511785395607469671202006250000 < (44976368008104929679617414172824416436321 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (44976368008104929679617414172824416436321 : Int) * 1099511627776 ≤ (954113276945 : Int) * 51830365214511785395607469671202006250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G031082E0LogArgument / pow2z q11EdgeS005G031082E0LogK)) = N3.frac (954113276945) 1099511627776 := root129_rup_cert (954113276945 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G031082E0LogUp = N3.frac (954113276945) (1099511627776) := by simp only [q11EdgeS005G031082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (954113276945 : Int) * 1099511627776 = (954113276945 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G031082E0LogArgument / pow2z q11EdgeS005G031082E0LogK)) = q11EdgeS005G031082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G031082E0LogY_exact : logCoordinate q11EdgeS005G031082E0LogDown = q11EdgeS005G031082E0LogY := by
  have hBridge1 : q11EdgeS005G031082E0LogDown = N3.frac (59632079809) (68719476736) := by simp only [q11EdgeS005G031082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((59632079809 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-9087396927 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082E0LogDown - (1 : Rat)) = N3.frac (-9087396927) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((59632079809 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (128351556545 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082E0LogDown + (1 : Rat)) = N3.frac (128351556545) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-9087396927 : Int) * 68719476736 * (128351556545 : Int) = (-9087396927 : Int) * 68719476736 * (128351556545 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082E0LogDown - (1 : Rat)) / (q11EdgeS005G031082E0LogDown + (1 : Rat))) = N3.frac (-9087396927) (128351556545) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082E0LogDown = ((q11EdgeS005G031082E0LogDown - (1 : Rat)) / (q11EdgeS005G031082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082E0LogDown = N3.frac (-9087396927) (128351556545) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-9087396927 : Int) * 128351556545 = (-9087396927 : Int) * 128351556545 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082E0LogDown = q11EdgeS005G031082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082E0LogH0 : Rat := ((13369997790173932774890345763048524791552286793473500110507710036450165863289275108037060543983719482579946933124 : Rat) / 13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875)
def q11EdgeS005G031082E0LogH1 : Rat := ((812663458795750718062111996762977945174170348769466250146604010995478618623602543135566443 : Rat) / 2430653531746625111262305322009938928841965789456475625483308208173716251471677508825390625)
def q11EdgeS005G031082E0LogH2 : Rat := ((9871606097140999203617217118679391732408736137930061046388209119264 : Rat) / 49181245628423228211591110458738262191129004841596617355931875796875)
def q11EdgeS005G031082E0LogH3 : Rat := ((2997050784413838450573392350411404073492242487 : Rat) / 20897545737968298039943255157897007560310498125)
def q11EdgeS005G031082E0LogH4 : Rat := ((181958569788947297097236 : Rat) / 1630938084684908901365475)
def q11EdgeS005G031082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082E0LogP1 : Rat := ((82580782908849043329 : Rat) / 16474122067524332337025)
def q11EdgeS005G031082E0LogP2 : Rat := ((6819585705838454262127990116038519402241 : Rat) / 271396697895692182336925391661000098185850625)
def q11EdgeS005G031082E0LogP3 : Rat := ((563166726702135463289164773825878087074410390502337788700289 : Rat) / 4471022329856657110144646405339842017375364076508783395993806890625)
def q11EdgeS005G031082E0LogP4 : Rat := ((46506749199276168426311734101115748650364860897570871263807636244261003955822081 : Rat) / 73656167628685609432191070363937543298241387559287140166160854793142916711262954812890625)
def q11EdgeS005G031082E0LogP5 : Rat := ((3840563759421714340712414831368300565788648710622351182942009506711204101258320913677324896583947649 : Rat) / 1213420696541000971061256130465460330249585994441855579912212371565650312293520409786706733606271788001962890625)
def q11EdgeS005G031082E0LogP6 : Rat := ((317156762064397736631098442708390566536339886520028274422749438537162286702820377572714193124481449161716198931868683521 : Rat) / 19990040674076850377240514400529413829196875364650906083463266549892990106081261050440850807588572175732763288560814479603730712890625)
theorem q11EdgeS005G031082E0LogH6_exact : hsum (q11EdgeS005G031082E0LogY ^ 2) 6 0 = q11EdgeS005G031082E0LogH6 := by
  have hBridge1 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge8 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082E0LogH5_exact : hsum (q11EdgeS005G031082E0LogY ^ 2) 5 1 = q11EdgeS005G031082E0LogH5 := by
  have hBridge1 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge8 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82580782908849043329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 16474122067524332337025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH6)) = q11EdgeS005G031082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082E0LogY ^ 2) 5 0 q11EdgeS005G031082E0LogH6 q11EdgeS005G031082E0LogH5 q11EdgeS005G031082E0LogH6_exact hBridge32
theorem q11EdgeS005G031082E0LogH4_exact : hsum (q11EdgeS005G031082E0LogY ^ 2) 4 2 = q11EdgeS005G031082E0LogH4 := by
  have hBridge1 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge8 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E0LogH4 = N3.frac (181958569788947297097236) (1630938084684908901365475) := by simp only [q11EdgeS005G031082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (181215342742767655707275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82580782908849043329 : Int) * (1 : Int) * (181215342742767655707275 : Int) = (82580782908849043329 : Int) * 16474122067524332337025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH5) = N3.frac (82580782908849043329) (181215342742767655707275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (181215342742767655707275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1630938084684908901365475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 181215342742767655707275 + (82580782908849043329 : Int) * 9) * (1630938084684908901365475 : Int) = (181958569788947297097236 : Int) * 9 * 181215342742767655707275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH5)) = N3.frac (181958569788947297097236) (1630938084684908901365475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1630938084684908901365475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1630938084684908901365475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (181958569788947297097236 : Int) * 1630938084684908901365475 = (181958569788947297097236 : Int) * 1630938084684908901365475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH5)) = q11EdgeS005G031082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082E0LogY ^ 2) 4 1 q11EdgeS005G031082E0LogH5 q11EdgeS005G031082E0LogH4 q11EdgeS005G031082E0LogH5_exact hBridge32
theorem q11EdgeS005G031082E0LogH3_exact : hsum (q11EdgeS005G031082E0LogY ^ 2) 3 3 = q11EdgeS005G031082E0LogH3 := by
  have hBridge1 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge8 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E0LogH3 = N3.frac (2997050784413838450573392350411404073492242487) (20897545737968298039943255157897007560310498125) := by simp only [q11EdgeS005G031082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082E0LogH4 = N3.frac (181958569788947297097236) (1630938084684908901365475) := by simp only [q11EdgeS005G031082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1630938084684908901365475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2985363676852614005706179308271001080044356875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82580782908849043329 : Int) * (181958569788947297097236 : Int) * (2985363676852614005706179308271001080044356875 : Int) = (1669586794460634981030434591486141921126516 : Int) * 16474122067524332337025 * 1630938084684908901365475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH4) = N3.frac (1669586794460634981030434591486141921126516) (2985363676852614005706179308271001080044356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2985363676852614005706179308271001080044356875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20897545737968298039943255157897007560310498125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2985363676852614005706179308271001080044356875 + (1669586794460634981030434591486141921126516 : Int) * 7) * (20897545737968298039943255157897007560310498125 : Int) = (2997050784413838450573392350411404073492242487 : Int) * 7 * 2985363676852614005706179308271001080044356875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH4)) = N3.frac (2997050784413838450573392350411404073492242487) (20897545737968298039943255157897007560310498125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20897545737968298039943255157897007560310498125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20897545737968298039943255157897007560310498125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2997050784413838450573392350411404073492242487 : Int) * 20897545737968298039943255157897007560310498125 = (2997050784413838450573392350411404073492242487 : Int) * 20897545737968298039943255157897007560310498125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH4)) = q11EdgeS005G031082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082E0LogY ^ 2) 3 2 q11EdgeS005G031082E0LogH4 q11EdgeS005G031082E0LogH3 q11EdgeS005G031082E0LogH4_exact hBridge32
theorem q11EdgeS005G031082E0LogH2_exact : hsum (q11EdgeS005G031082E0LogY ^ 2) 2 4 = q11EdgeS005G031082E0LogH2 := by
  have hBridge1 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge8 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E0LogH2 = N3.frac (9871606097140999203617217118679391732408736137930061046388209119264) (49181245628423228211591110458738262191129004841596617355931875796875) := by simp only [q11EdgeS005G031082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082E0LogH3 = N3.frac (2997050784413838450573392350411404073492242487) (20897545737968298039943255157897007560310498125) := by simp only [q11EdgeS005G031082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20897545737968298039943255157897007560310498125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49181245628423228211591110458738262191129004841596617355931875796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82580782908849043329 : Int) * (2997050784413838450573392350411404073492242487 : Int) * (49181245628423228211591110458738262191129004841596617355931875796875 : Int) = (35356971456353561298995026931739294182935169610737575201833959889 : Int) * 16474122067524332337025 * 20897545737968298039943255157897007560310498125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH3) = N3.frac (35356971456353561298995026931739294182935169610737575201833959889) (49181245628423228211591110458738262191129004841596617355931875796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49181245628423228211591110458738262191129004841596617355931875796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49181245628423228211591110458738262191129004841596617355931875796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49181245628423228211591110458738262191129004841596617355931875796875 + (35356971456353561298995026931739294182935169610737575201833959889 : Int) * 5) * (49181245628423228211591110458738262191129004841596617355931875796875 : Int) = (9871606097140999203617217118679391732408736137930061046388209119264 : Int) * 5 * 49181245628423228211591110458738262191129004841596617355931875796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH3)) = N3.frac (9871606097140999203617217118679391732408736137930061046388209119264) (49181245628423228211591110458738262191129004841596617355931875796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49181245628423228211591110458738262191129004841596617355931875796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49181245628423228211591110458738262191129004841596617355931875796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9871606097140999203617217118679391732408736137930061046388209119264 : Int) * 49181245628423228211591110458738262191129004841596617355931875796875 = (9871606097140999203617217118679391732408736137930061046388209119264 : Int) * 49181245628423228211591110458738262191129004841596617355931875796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH3)) = q11EdgeS005G031082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082E0LogY ^ 2) 2 3 q11EdgeS005G031082E0LogH3 q11EdgeS005G031082E0LogH2 q11EdgeS005G031082E0LogH3_exact hBridge32
theorem q11EdgeS005G031082E0LogH1_exact : hsum (q11EdgeS005G031082E0LogY ^ 2) 1 5 = q11EdgeS005G031082E0LogH1 := by
  have hBridge1 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge8 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E0LogH1 = N3.frac (812663458795750718062111996762977945174170348769466250146604010995478618623602543135566443) (2430653531746625111262305322009938928841965789456475625483308208173716251471677508825390625) := by simp only [q11EdgeS005G031082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082E0LogH2 = N3.frac (9871606097140999203617217118679391732408736137930061046388209119264) (49181245628423228211591110458738262191129004841596617355931875796875) := by simp only [q11EdgeS005G031082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49181245628423228211591110458738262191129004841596617355931875796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (810217843915541703754101774003312976280655263152158541827769402724572083823892502941796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82580782908849043329 : Int) * (9871606097140999203617217118679391732408736137930061046388209119264 : Int) * (810217843915541703754101774003312976280655263152158541827769402724572083823892502941796875 : Int) = (815204960069671436003407586554989631171695205769236106278202756968844933236680064589856 : Int) * 16474122067524332337025 * 49181245628423228211591110458738262191129004841596617355931875796875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH2) = N3.frac (815204960069671436003407586554989631171695205769236106278202756968844933236680064589856) (810217843915541703754101774003312976280655263152158541827769402724572083823892502941796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (810217843915541703754101774003312976280655263152158541827769402724572083823892502941796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2430653531746625111262305322009938928841965789456475625483308208173716251471677508825390625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 810217843915541703754101774003312976280655263152158541827769402724572083823892502941796875 + (815204960069671436003407586554989631171695205769236106278202756968844933236680064589856 : Int) * 3) * (2430653531746625111262305322009938928841965789456475625483308208173716251471677508825390625 : Int) = (812663458795750718062111996762977945174170348769466250146604010995478618623602543135566443 : Int) * 3 * 810217843915541703754101774003312976280655263152158541827769402724572083823892502941796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH2)) = N3.frac (812663458795750718062111996762977945174170348769466250146604010995478618623602543135566443) (2430653531746625111262305322009938928841965789456475625483308208173716251471677508825390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2430653531746625111262305322009938928841965789456475625483308208173716251471677508825390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2430653531746625111262305322009938928841965789456475625483308208173716251471677508825390625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (812663458795750718062111996762977945174170348769466250146604010995478618623602543135566443 : Int) * 2430653531746625111262305322009938928841965789456475625483308208173716251471677508825390625 = (812663458795750718062111996762977945174170348769466250146604010995478618623602543135566443 : Int) * 2430653531746625111262305322009938928841965789456475625483308208173716251471677508825390625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH2)) = q11EdgeS005G031082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082E0LogY ^ 2) 1 4 q11EdgeS005G031082E0LogH2 q11EdgeS005G031082E0LogH1 q11EdgeS005G031082E0LogH2_exact hBridge32
theorem q11EdgeS005G031082E0LogH0_exact : hsum (q11EdgeS005G031082E0LogY ^ 2) 0 6 = q11EdgeS005G031082E0LogH0 := by
  have hBridge1 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge8 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E0LogH0 = N3.frac (13369997790173932774890345763048524791552286793473500110507710036450165863289275108037060543983719482579946933124) (13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875) := by simp only [q11EdgeS005G031082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082E0LogH1 = N3.frac (812663458795750718062111996762977945174170348769466250146604010995478618623602543135566443) (2430653531746625111262305322009938928841965789456475625483308208173716251471677508825390625) := by simp only [q11EdgeS005G031082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2430653531746625111262305322009938928841965789456475625483308208173716251471677508825390625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82580782908849043329 : Int) * (812663458795750718062111996762977945174170348769466250146604010995478618623602543135566443 : Int) * (13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 : Int) = (22370128222922093216528327928461158806840854613088731473373949228012428060550600383286474314729814558355136249 : Int) * 16474122067524332337025 * 2430653531746625111262305322009938928841965789456475625483308208173716251471677508825390625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH1) = N3.frac (22370128222922093216528327928461158806840854613088731473373949228012428060550600383286474314729814558355136249) (13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 + (22370128222922093216528327928461158806840854613088731473373949228012428060550600383286474314729814558355136249 : Int) * 1) * (13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 : Int) = (13369997790173932774890345763048524791552286793473500110507710036450165863289275108037060543983719482579946933124 : Int) * 1 * 13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH1)) = N3.frac (13369997790173932774890345763048524791552286793473500110507710036450165863289275108037060543983719482579946933124) (13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13369997790173932774890345763048524791552286793473500110507710036450165863289275108037060543983719482579946933124 : Int) * 13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 = (13369997790173932774890345763048524791552286793473500110507710036450165863289275108037060543983719482579946933124 : Int) * 13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082E0LogY ^ 2) * q11EdgeS005G031082E0LogH1)) = q11EdgeS005G031082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082E0LogY ^ 2) 0 5 q11EdgeS005G031082E0LogH1 q11EdgeS005G031082E0LogH0 q11EdgeS005G031082E0LogH1_exact hBridge32
theorem q11EdgeS005G031082E0LogP0_exact : (q11EdgeS005G031082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082E0LogP0 := by
  have hBridge1 : q11EdgeS005G031082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082E0LogP1_exact : (q11EdgeS005G031082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082E0LogP1 := by
  have hBridge1 : q11EdgeS005G031082E0LogP1 = N3.frac (82580782908849043329) (16474122067524332337025) := by simp only [q11EdgeS005G031082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge10 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (82580782908849043329 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 1 * 16474122067524332337025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E0LogP0 * (q11EdgeS005G031082E0LogY ^ 2)) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82580782908849043329 : Int) * 16474122067524332337025 = (82580782908849043329 : Int) * 16474122067524332337025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082E0LogP0 * (q11EdgeS005G031082E0LogY ^ 2)) = q11EdgeS005G031082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E0LogY ^ 2) 0 q11EdgeS005G031082E0LogP0 q11EdgeS005G031082E0LogP1 q11EdgeS005G031082E0LogP0_exact hBridge19
theorem q11EdgeS005G031082E0LogP2_exact : (q11EdgeS005G031082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082E0LogP2 := by
  have hBridge1 : q11EdgeS005G031082E0LogP2 = N3.frac (6819585705838454262127990116038519402241) (271396697895692182336925391661000098185850625) := by simp only [q11EdgeS005G031082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E0LogP1 = N3.frac (82580782908849043329) (16474122067524332337025) := by simp only [q11EdgeS005G031082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge10 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge9.trans hBridge8
  have hInt11 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (271396697895692182336925391661000098185850625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82580782908849043329 : Int) * (82580782908849043329 : Int) * (271396697895692182336925391661000098185850625 : Int) = (6819585705838454262127990116038519402241 : Int) * 16474122067524332337025 * 16474122067524332337025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E0LogP1 * (q11EdgeS005G031082E0LogY ^ 2)) = N3.frac (6819585705838454262127990116038519402241) (271396697895692182336925391661000098185850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (271396697895692182336925391661000098185850625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (271396697895692182336925391661000098185850625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6819585705838454262127990116038519402241 : Int) * 271396697895692182336925391661000098185850625 = (6819585705838454262127990116038519402241 : Int) * 271396697895692182336925391661000098185850625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082E0LogP1 * (q11EdgeS005G031082E0LogY ^ 2)) = q11EdgeS005G031082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E0LogY ^ 2) 1 q11EdgeS005G031082E0LogP1 q11EdgeS005G031082E0LogP2 q11EdgeS005G031082E0LogP1_exact hBridge19
theorem q11EdgeS005G031082E0LogP3_exact : (q11EdgeS005G031082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082E0LogP3 := by
  have hBridge1 : q11EdgeS005G031082E0LogP3 = N3.frac (563166726702135463289164773825878087074410390502337788700289) (4471022329856657110144646405339842017375364076508783395993806890625) := by simp only [q11EdgeS005G031082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E0LogP2 = N3.frac (6819585705838454262127990116038519402241) (271396697895692182336925391661000098185850625) := by simp only [q11EdgeS005G031082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge10 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge9.trans hBridge8
  have hInt11 : (271396697895692182336925391661000098185850625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4471022329856657110144646405339842017375364076508783395993806890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6819585705838454262127990116038519402241 : Int) * (82580782908849043329 : Int) * (4471022329856657110144646405339842017375364076508783395993806890625 : Int) = (563166726702135463289164773825878087074410390502337788700289 : Int) * 271396697895692182336925391661000098185850625 * 16474122067524332337025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E0LogP2 * (q11EdgeS005G031082E0LogY ^ 2)) = N3.frac (563166726702135463289164773825878087074410390502337788700289) (4471022329856657110144646405339842017375364076508783395993806890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4471022329856657110144646405339842017375364076508783395993806890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4471022329856657110144646405339842017375364076508783395993806890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (563166726702135463289164773825878087074410390502337788700289 : Int) * 4471022329856657110144646405339842017375364076508783395993806890625 = (563166726702135463289164773825878087074410390502337788700289 : Int) * 4471022329856657110144646405339842017375364076508783395993806890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082E0LogP2 * (q11EdgeS005G031082E0LogY ^ 2)) = q11EdgeS005G031082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E0LogY ^ 2) 2 q11EdgeS005G031082E0LogP2 q11EdgeS005G031082E0LogP3 q11EdgeS005G031082E0LogP2_exact hBridge19
theorem q11EdgeS005G031082E0LogP4_exact : (q11EdgeS005G031082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082E0LogP4 := by
  have hBridge1 : q11EdgeS005G031082E0LogP4 = N3.frac (46506749199276168426311734101115748650364860897570871263807636244261003955822081) (73656167628685609432191070363937543298241387559287140166160854793142916711262954812890625) := by simp only [q11EdgeS005G031082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E0LogP3 = N3.frac (563166726702135463289164773825878087074410390502337788700289) (4471022329856657110144646405339842017375364076508783395993806890625) := by simp only [q11EdgeS005G031082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge10 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge9.trans hBridge8
  have hInt11 : (4471022329856657110144646405339842017375364076508783395993806890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (73656167628685609432191070363937543298241387559287140166160854793142916711262954812890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (563166726702135463289164773825878087074410390502337788700289 : Int) * (82580782908849043329 : Int) * (73656167628685609432191070363937543298241387559287140166160854793142916711262954812890625 : Int) = (46506749199276168426311734101115748650364860897570871263807636244261003955822081 : Int) * 4471022329856657110144646405339842017375364076508783395993806890625 * 16474122067524332337025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E0LogP3 * (q11EdgeS005G031082E0LogY ^ 2)) = N3.frac (46506749199276168426311734101115748650364860897570871263807636244261003955822081) (73656167628685609432191070363937543298241387559287140166160854793142916711262954812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (73656167628685609432191070363937543298241387559287140166160854793142916711262954812890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (73656167628685609432191070363937543298241387559287140166160854793142916711262954812890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (46506749199276168426311734101115748650364860897570871263807636244261003955822081 : Int) * 73656167628685609432191070363937543298241387559287140166160854793142916711262954812890625 = (46506749199276168426311734101115748650364860897570871263807636244261003955822081 : Int) * 73656167628685609432191070363937543298241387559287140166160854793142916711262954812890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082E0LogP3 * (q11EdgeS005G031082E0LogY ^ 2)) = q11EdgeS005G031082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E0LogY ^ 2) 3 q11EdgeS005G031082E0LogP3 q11EdgeS005G031082E0LogP4 q11EdgeS005G031082E0LogP3_exact hBridge19
theorem q11EdgeS005G031082E0LogP5_exact : (q11EdgeS005G031082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082E0LogP5 := by
  have hBridge1 : q11EdgeS005G031082E0LogP5 = N3.frac (3840563759421714340712414831368300565788648710622351182942009506711204101258320913677324896583947649) (1213420696541000971061256130465460330249585994441855579912212371565650312293520409786706733606271788001962890625) := by simp only [q11EdgeS005G031082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E0LogP4 = N3.frac (46506749199276168426311734101115748650364860897570871263807636244261003955822081) (73656167628685609432191070363937543298241387559287140166160854793142916711262954812890625) := by simp only [q11EdgeS005G031082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge10 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge9.trans hBridge8
  have hInt11 : (73656167628685609432191070363937543298241387559287140166160854793142916711262954812890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1213420696541000971061256130465460330249585994441855579912212371565650312293520409786706733606271788001962890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46506749199276168426311734101115748650364860897570871263807636244261003955822081 : Int) * (82580782908849043329 : Int) * (1213420696541000971061256130465460330249585994441855579912212371565650312293520409786706733606271788001962890625 : Int) = (3840563759421714340712414831368300565788648710622351182942009506711204101258320913677324896583947649 : Int) * 73656167628685609432191070363937543298241387559287140166160854793142916711262954812890625 * 16474122067524332337025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E0LogP4 * (q11EdgeS005G031082E0LogY ^ 2)) = N3.frac (3840563759421714340712414831368300565788648710622351182942009506711204101258320913677324896583947649) (1213420696541000971061256130465460330249585994441855579912212371565650312293520409786706733606271788001962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1213420696541000971061256130465460330249585994441855579912212371565650312293520409786706733606271788001962890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1213420696541000971061256130465460330249585994441855579912212371565650312293520409786706733606271788001962890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3840563759421714340712414831368300565788648710622351182942009506711204101258320913677324896583947649 : Int) * 1213420696541000971061256130465460330249585994441855579912212371565650312293520409786706733606271788001962890625 = (3840563759421714340712414831368300565788648710622351182942009506711204101258320913677324896583947649 : Int) * 1213420696541000971061256130465460330249585994441855579912212371565650312293520409786706733606271788001962890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082E0LogP4 * (q11EdgeS005G031082E0LogY ^ 2)) = q11EdgeS005G031082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E0LogY ^ 2) 4 q11EdgeS005G031082E0LogP4 q11EdgeS005G031082E0LogP5 q11EdgeS005G031082E0LogP4_exact hBridge19
theorem q11EdgeS005G031082E0LogP6_exact : (q11EdgeS005G031082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082E0LogP6 := by
  have hBridge1 : q11EdgeS005G031082E0LogP6 = N3.frac (317156762064397736631098442708390566536339886520028274422749438537162286702820377572714193124481449161716198931868683521) (19990040674076850377240514400529413829196875364650906083463266549892990106081261050440850807588572175732763288560814479603730712890625) := by simp only [q11EdgeS005G031082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E0LogP5 = N3.frac (3840563759421714340712414831368300565788648710622351182942009506711204101258320913677324896583947649) (1213420696541000971061256130465460330249585994441855579912212371565650312293520409786706733606271788001962890625) := by simp only [q11EdgeS005G031082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge10 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge9.trans hBridge8
  have hInt11 : (1213420696541000971061256130465460330249585994441855579912212371565650312293520409786706733606271788001962890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19990040674076850377240514400529413829196875364650906083463266549892990106081261050440850807588572175732763288560814479603730712890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3840563759421714340712414831368300565788648710622351182942009506711204101258320913677324896583947649 : Int) * (82580782908849043329 : Int) * (19990040674076850377240514400529413829196875364650906083463266549892990106081261050440850807588572175732763288560814479603730712890625 : Int) = (317156762064397736631098442708390566536339886520028274422749438537162286702820377572714193124481449161716198931868683521 : Int) * 1213420696541000971061256130465460330249585994441855579912212371565650312293520409786706733606271788001962890625 * 16474122067524332337025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E0LogP5 * (q11EdgeS005G031082E0LogY ^ 2)) = N3.frac (317156762064397736631098442708390566536339886520028274422749438537162286702820377572714193124481449161716198931868683521) (19990040674076850377240514400529413829196875364650906083463266549892990106081261050440850807588572175732763288560814479603730712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19990040674076850377240514400529413829196875364650906083463266549892990106081261050440850807588572175732763288560814479603730712890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19990040674076850377240514400529413829196875364650906083463266549892990106081261050440850807588572175732763288560814479603730712890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (317156762064397736631098442708390566536339886520028274422749438537162286702820377572714193124481449161716198931868683521 : Int) * 19990040674076850377240514400529413829196875364650906083463266549892990106081261050440850807588572175732763288560814479603730712890625 = (317156762064397736631098442708390566536339886520028274422749438537162286702820377572714193124481449161716198931868683521 : Int) * 19990040674076850377240514400529413829196875364650906083463266549892990106081261050440850807588572175732763288560814479603730712890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082E0LogP5 * (q11EdgeS005G031082E0LogY ^ 2)) = q11EdgeS005G031082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E0LogY ^ 2) 5 q11EdgeS005G031082E0LogP5 q11EdgeS005G031082E0LogP6 q11EdgeS005G031082E0LogP5_exact hBridge19
def q11EdgeS005G031082E0LogPositive : QI := ⟨((-840100189841 : Rat) / 549755813888), ((-52506261865 : Rat) / 34359738368)⟩
theorem q11EdgeS005G031082E0LogPositive_exact : logPos q11EdgeS005G031082E0LogArgument q11EdgeS005G031082E0LogK = q11EdgeS005G031082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082E0LogArgument q11EdgeS005G031082E0LogK q11EdgeS005G031082E0LogDown q11EdgeS005G031082E0LogUp q11EdgeS005G031082E0LogY q11EdgeS005G031082E0LogH0 q11EdgeS005G031082E0LogP6 q11EdgeS005G031082E0LogPositive
    q11EdgeS005G031082E0LogDown_exact q11EdgeS005G031082E0LogUp_exact q11EdgeS005G031082E0LogY_exact q11EdgeS005G031082E0LogH0_exact q11EdgeS005G031082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E0LogDown = N3.frac (59632079809) (68719476736) := by simp only [q11EdgeS005G031082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082E0LogUp = N3.frac (954113276945) (1099511627776) := by simp only [q11EdgeS005G031082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082E0LogY = N3.frac (-9087396927) (128351556545) := by simp only [q11EdgeS005G031082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082E0LogH0 = N3.frac (13369997790173932774890345763048524791552286793473500110507710036450165863289275108037060543983719482579946933124) (13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875) := by simp only [q11EdgeS005G031082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082E0LogP6 = N3.frac (317156762064397736631098442708390566536339886520028274422749438537162286702820377572714193124481449161716198931868683521) (19990040674076850377240514400529413829196875364650906083463266549892990106081261050440850807588572175732763288560814479603730712890625) := by simp only [q11EdgeS005G031082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (59632079809 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (128351556545 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-9087396927 : Int) * 1 < (0 : Int) * 128351556545 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G031082E0LogY) = N3.frac (9087396927) (128351556545) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9087396927) (128351556545))
  have hInt18 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-9087396927 : Int) * (13369997790173932774890345763048524791552286793473500110507710036450165863289275108037060543983719482579946933124 : Int) * (1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875 : Int) = (-121498476832423387494043110849094634342635566566833768560161924595044295254695260728833576989510600764027039791894112109948 : Int) * 128351556545 * 13347627661951010681673817435120063632745445938860411379034336087222153435228724507653774069668989668021591796875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogH0) = N3.frac (-121498476832423387494043110849094634342635566566833768560161924595044295254695260728833576989510600764027039791894112109948) (1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-121498476832423387494043110849094634342635566566833768560161924595044295254695260728833576989510600764027039791894112109948 : Int) * (1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875 : Int) = (-242996953664846774988086221698189268685271133133667537120323849190088590509390521457667153979021201528054079583788224219896 : Int) * 1 * 1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogH0)) = N3.frac (-242996953664846774988086221698189268685271133133667537120323849190088590509390521457667153979021201528054079583788224219896) (1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (19990040674076850377240514400529413829196875364650906083463266549892990106081261050440850807588572175732763288560814479603730712890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2565752835915624776869890465144437837033867720303308266357119946008997183299814526080564959608113536709377444040813531350112991788534215087890625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9087396927 : Int) * (317156762064397736631098442708390566536339886520028274422749438537162286702820377572714193124481449161716198931868683521 : Int) * (2565752835915624776869890465144437837033867720303308266357119946008997183299814526080564959608113536709377444040813531350112991788534215087890625 : Int) = (2882129384961278167967199320902713991458124118589633664942405946653583939483502861387262677648697249580686512219584156996270939967 : Int) * 128351556545 * 19990040674076850377240514400529413829196875364650906083463266549892990106081261050440850807588572175732763288560814479603730712890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G031082E0LogY) * q11EdgeS005G031082E0LogP6) = N3.frac (2882129384961278167967199320902713991458124118589633664942405946653583939483502861387262677648697249580686512219584156996270939967) (2565752835915624776869890465144437837033867720303308266357119946008997183299814526080564959608113536709377444040813531350112991788534215087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (128351556545 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-9087396927 : Int) * (-9087396927 : Int) * (16474122067524332337025 : Int) = (82580782908849043329 : Int) * 128351556545 * 128351556545 := by decide +kernel
  have hBridge37 : (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) = N3.frac (82580782908849043329) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G031082E0LogY ^ 2) = (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogY) := pow_two q11EdgeS005G031082E0LogY
  have hBridge39 : (q11EdgeS005G031082E0LogY ^ 2) = N3.frac (82580782908849043329) (16474122067524332337025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 16474122067524332337025 - (82580782908849043329 : Int) * 1) * (16474122067524332337025 : Int) = (16391541284615483293696 : Int) * 1 * 16474122067524332337025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G031082E0LogY ^ 2)) = N3.frac (16391541284615483293696) (16474122067524332337025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2565752835915624776869890465144437837033867720303308266357119946008997183299814526080564959608113536709377444040813531350112991788534215087890625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (16474122067524332337025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2552891338527657881489595251157335079565881159475736732172419515051140417634814822369127875724768468588114607424716818483772681669836800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (16391541284615483293696 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2882129384961278167967199320902713991458124118589633664942405946653583939483502861387262677648697249580686512219584156996270939967 : Int) * 16474122067524332337025 * (2552891338527657881489595251157335079565881159475736732172419515051140417634814822369127875724768468588114607424716818483772681669836800000000000 : Int) = (2882129384961278167967199320902713991458124118589633664942405946653583939483502861387262677648697249580686512219584156996270939967 : Int) * 2565752835915624776869890465144437837033867720303308266357119946008997183299814526080564959608113536709377444040813531350112991788534215087890625 * (16391541284615483293696 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G031082E0LogY) * q11EdgeS005G031082E0LogP6) / ((1 : Rat) - (q11EdgeS005G031082E0LogY ^ 2))) = N3.frac (2882129384961278167967199320902713991458124118589633664942405946653583939483502861387262677648697249580686512219584156996270939967) (2552891338527657881489595251157335079565881159475736732172419515051140417634814822369127875724768468588114607424716818483772681669836800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2552891338527657881489595251157335079565881159475736732172419515051140417634814822369127875724768468588114607424716818483772681669836800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1276445669263828940744797625578667539782940579737868366086209757525570208817407411184563937862384234294057303712358409241886340834918400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2882129384961278167967199320902713991458124118589633664942405946653583939483502861387262677648697249580686512219584156996270939967 : Int) * (1276445669263828940744797625578667539782940579737868366086209757525570208817407411184563937862384234294057303712358409241886340834918400000000000 : Int) = (2882129384961278167967199320902713991458124118589633664942405946653583939483502861387262677648697249580686512219584156996270939967 : Int) * 1 * 2552891338527657881489595251157335079565881159475736732172419515051140417634814822369127875724768468588114607424716818483772681669836800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G031082E0LogY) * q11EdgeS005G031082E0LogP6) / ((1 : Rat) - (q11EdgeS005G031082E0LogY ^ 2)))) = N3.frac (2882129384961278167967199320902713991458124118589633664942405946653583939483502861387262677648697249580686512219584156996270939967) (1276445669263828940744797625578667539782940579737868366086209757525570208817407411184563937862384234294057303712358409241886340834918400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS005G031082E0LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G031082E0LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G031082E0LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G031082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((954113276945 : Int) * 68719476736 - (59632079809 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeS005G031082E0LogUp - q11EdgeS005G031082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (954113276944 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (59632079809 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (954113276944 : Int) = (1 : Int) * 1099511627776 * (59632079809 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082E0LogUp - q11EdgeS005G031082E0LogDown) / q11EdgeS005G031082E0LogDown) = N3.frac (1) (954113276944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1276445669263828940744797625578667539782940579737868366086209757525570208817407411184563937862384234294057303712358409241886340834918400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2808180472380423669638554776273068587522469275423310405389661466556254459398296304606040663297245315446926068167188500332149949836820480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-242996953664846774988086221698189268685271133133667537120323849190088590509390521457667153979021201528054079583788224219896 : Int) * 1276445669263828940744797625578667539782940579737868366086209757525570208817407411184563937862384234294057303712358409241886340834918400000000000 - (2882129384961278167967199320902713991458124118589633664942405946653583939483502861387262677648697249580686512219584156996270939967 : Int) * 1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875) * (2808180472380423669638554776273068587522469275423310405389661466556254459398296304606040663297245315446926068167188500332149949836820480000000000 : Int) = (-398309459803319498399767725039797196297588763473139599239289963496480509364456820868305753440514935750077296222447910256458249408571846821525489 : Int) * 1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875 * 1276445669263828940744797625578667539782940579737868366086209757525570208817407411184563937862384234294057303712358409241886340834918400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082E0LogY) * q11EdgeS005G031082E0LogP6) / ((1 : Rat) - (q11EdgeS005G031082E0LogY ^ 2))))) = N3.frac (-398309459803319498399767725039797196297588763473139599239289963496480509364456820868305753440514935750077296222447910256458249408571846821525489) (2808180472380423669638554776273068587522469275423310405389661466556254459398296304606040663297245315446926068167188500332149949836820480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G031082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2808180472380423669638554776273068587522469275423310405389661466556254459398296304606040663297245315446926068167188500332149949836820480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (137118187127950374494070057435208427125120570089028828388167063796692112275307436748341829262560806418306936922226000992780759269376000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-398309459803319498399767725039797196297588763473139599239289963496480509364456820868305753440514935750077296222447910256458249408571846821525489 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 2808180472380423669638554776273068587522469275423310405389661466556254459398296304606040663297245315446926068167188500332149949836820480000000000) * (137118187127950374494070057435208427125120570089028828388167063796692112275307436748341829262560806418306936922226000992780759269376000000000000000000000 : Int) = (-209534873714418533840209126920976422456947490403660740804145452765834506770087456342497296468237107211635925409646334458860786205511386594097731131144461 : Int) * 2808180472380423669638554776273068587522469275423310405389661466556254459398296304606040663297245315446926068167188500332149949836820480000000000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082E0LogY) * q11EdgeS005G031082E0LogP6) / ((1 : Rat) - (q11EdgeS005G031082E0LogY ^ 2))))) + ((q11EdgeS005G031082E0LogK : Rat) * L2.hi)) = N3.frac (-209534873714418533840209126920976422456947490403660740804145452765834506770087456342497296468237107211635925409646334458860786205511386594097731131144461) (137118187127950374494070057435208427125120570089028828388167063796692112275307436748341829262560806418306936922226000992780759269376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1276445669263828940744797625578667539782940579737868366086209757525570208817407411184563937862384234294057303712358409241886340834918400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (14040902361902118348192773881365342937612346377116552026948307332781272296991481523030203316486226577234630340835942501660749749184102400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-242996953664846774988086221698189268685271133133667537120323849190088590509390521457667153979021201528054079583788224219896 : Int) * 1276445669263828940744797625578667539782940579737868366086209757525570208817407411184563937862384234294057303712358409241886340834918400000000000 + (2882129384961278167967199320902713991458124118589633664942405946653583939483502861387262677648697249580686512219584156996270939967 : Int) * 1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875) * (14040902361902118348192773881365342937612346377116552026948307332781272296991481523030203316486226577234630340835942501660749749184102400000000000 : Int) = (-1991547299016534085152369477079290703102883957657885917465840845541773813891457725494860130139624158971478209772748776179022416191405316146948171 : Int) * 1713188786594511292528755973769819716222325218012882703978087015795628278618425628652350667785774096808094117797509716796875 * 1276445669263828940744797625578667539782940579737868366086209757525570208817407411184563937862384234294057303712358409241886340834918400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082E0LogY) * q11EdgeS005G031082E0LogP6) / ((1 : Rat) - (q11EdgeS005G031082E0LogY ^ 2))))) = N3.frac (-1991547299016534085152369477079290703102883957657885917465840845541773813891457725494860130139624158971478209772748776179022416191405316146948171) (14040902361902118348192773881365342937612346377116552026948307332781272296991481523030203316486226577234630340835942501660749749184102400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14040902361902118348192773881365342937612346377116552026948307332781272296991481523030203316486226577234630340835942501660749749184102400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (954113276944 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (14040902361902118348192773881365342937612346377116552026948307332781272296991481523030203316486226577234630340835942501660749749184102400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1991547299016534085152369477079290703102883957657885917465840845541773813891457725494860130139624158971478209772748776179022416191405316146948171 : Int) * 954113276944 + (1 : Int) * 14040902361902118348192773881365342937612346377116552026948307332781272296991481523030203316486226577234630340835942501660749749184102400000000000) * (14040902361902118348192773881365342937612346377116552026948307332781272296991481523030203316486226577234630340835942501660749749184102400000000000 : Int) = (-1991547299001817905531774778650263311009071938631904142512958042901233948224488807741982301863483985628150888813079371730961864623635716146948171 : Int) * 14040902361902118348192773881365342937612346377116552026948307332781272296991481523030203316486226577234630340835942501660749749184102400000000000 * 954113276944 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082E0LogY) * q11EdgeS005G031082E0LogP6) / ((1 : Rat) - (q11EdgeS005G031082E0LogY ^ 2))))) + ((q11EdgeS005G031082E0LogUp - q11EdgeS005G031082E0LogDown) / q11EdgeS005G031082E0LogDown)) = N3.frac (-1991547299001817905531774778650263311009071938631904142512958042901233948224488807741982301863483985628150888813079371730961864623635716146948171) (14040902361902118348192773881365342937612346377116552026948307332781272296991481523030203316486226577234630340835942501660749749184102400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G031082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14040902361902118348192773881365342937612346377116552026948307332781272296991481523030203316486226577234630340835942501660749749184102400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (137118187127950374494070057435208427125120570089028828388167063796692112275307436748341829262560806418306936922226000992780759269376000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1991547299001817905531774778650263311009071938631904142512958042901233948224488807741982301863483985628150888813079371730961864623635716146948171 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 14040902361902118348192773881365342937612346377116552026948307332781272296991481523030203316486226577234630340835942501660749749184102400000000000) * (137118187127950374494070057435208427125120570089028828388167063796692112275307436748341829262560806418306936922226000992780759269376000000000000000000000 : Int) = (-209534873714274201940842470170268151879064117098030618347517362264512224517629527521548966293109434788117409795074726717593221331479204924527411077449459 : Int) * 14040902361902118348192773881365342937612346377116552026948307332781272296991481523030203316486226577234630340835942501660749749184102400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082E0LogY) * q11EdgeS005G031082E0LogP6) / ((1 : Rat) - (q11EdgeS005G031082E0LogY ^ 2))))) + ((q11EdgeS005G031082E0LogUp - q11EdgeS005G031082E0LogDown) / q11EdgeS005G031082E0LogDown)) + ((q11EdgeS005G031082E0LogK : Rat) * L2.lo)) = N3.frac (-209534873714274201940842470170268151879064117098030618347517362264512224517629527521548966293109434788117409795074726717593221331479204924527411077449459) (137118187127950374494070057435208427125120570089028828388167063796692112275307436748341829262560806418306936922226000992780759269376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (137118187127950374494070057435208427125120570089028828388167063796692112275307436748341829262560806418306936922226000992780759269376000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1680200379682 : Int) * 137118187127950374494070057435208427125120570089028828388167063796692112275307436748341829262560806418306936922226000992780759269376000000000000000000000 ≤ (-209534873714418533840209126920976422456947490403660740804145452765834506770087456342497296468237107211635925409646334458860786205511386594097731131144461 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-209534873714418533840209126920976422456947490403660740804145452765834506770087456342497296468237107211635925409646334458860786205511386594097731131144461 : Int) * 1099511627776 < ((-1680200379682 : Int)+1) * 137118187127950374494070057435208427125120570089028828388167063796692112275307436748341829262560806418306936922226000992780759269376000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082E0LogY) * q11EdgeS005G031082E0LogP6) / ((1 : Rat) - (q11EdgeS005G031082E0LogY ^ 2))))) + ((q11EdgeS005G031082E0LogK : Rat) * L2.hi))) = N3.frac (-1680200379682) 1099511627776 := root129_rdn_cert (-1680200379682 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (137118187127950374494070057435208427125120570089028828388167063796692112275307436748341829262560806418306936922226000992780759269376000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1680200379680 : Int)-1) * 137118187127950374494070057435208427125120570089028828388167063796692112275307436748341829262560806418306936922226000992780759269376000000000000000000000 < (-209534873714274201940842470170268151879064117098030618347517362264512224517629527521548966293109434788117409795074726717593221331479204924527411077449459 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-209534873714274201940842470170268151879064117098030618347517362264512224517629527521548966293109434788117409795074726717593221331479204924527411077449459 : Int) * 1099511627776 ≤ (-1680200379680 : Int) * 137118187127950374494070057435208427125120570089028828388167063796692112275307436748341829262560806418306936922226000992780759269376000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082E0LogY) * q11EdgeS005G031082E0LogP6) / ((1 : Rat) - (q11EdgeS005G031082E0LogY ^ 2))))) + ((q11EdgeS005G031082E0LogUp - q11EdgeS005G031082E0LogDown) / q11EdgeS005G031082E0LogDown)) + ((q11EdgeS005G031082E0LogK : Rat) * L2.lo))) = N3.frac (-1680200379680) 1099511627776 := root129_rup_cert (-1680200379680 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G031082E0LogPositive.lo = N3.frac (-840100189841) (549755813888) := by simp only [q11EdgeS005G031082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G031082E0LogPositive.hi = N3.frac (-52506261865) (34359738368) := by simp only [q11EdgeS005G031082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1680200379682 : Int) * 549755813888 = (-840100189841 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082E0LogY) * q11EdgeS005G031082E0LogP6) / ((1 : Rat) - (q11EdgeS005G031082E0LogY ^ 2))))) + ((q11EdgeS005G031082E0LogK : Rat) * L2.hi))) = q11EdgeS005G031082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1680200379680 : Int) * 34359738368 = (-52506261865 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G031082E0LogY * q11EdgeS005G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082E0LogY) * q11EdgeS005G031082E0LogP6) / ((1 : Rat) - (q11EdgeS005G031082E0LogY ^ 2))))) + ((q11EdgeS005G031082E0LogUp - q11EdgeS005G031082E0LogDown) / q11EdgeS005G031082E0LogDown)) + ((q11EdgeS005G031082E0LogK : Rat) * L2.lo))) = q11EdgeS005G031082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G031082E0LogValue : QI := ⟨((-840100189841 : Rat) / 549755813888), ((-52506261865 : Rat) / 34359738368)⟩
theorem q11EdgeS005G031082E0LogValue_exact : logI q11EdgeS005G031082E0LogArgument = q11EdgeS005G031082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082E0LogArgument q11EdgeS005G031082E0LogK q11EdgeS005G031082E0LogPositive q11EdgeS005G031082E0LogValue q11EdgeS005G031082E0LogK_exact q11EdgeS005G031082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E0LogArgument = N3.frac (44976368008104929679617414172824416436321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 207321460858047141582429878684808025000000 < (44976368008104929679617414172824416436321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082E0LogPositive.lo = N3.frac (-840100189841) (549755813888) := by simp only [q11EdgeS005G031082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082E0LogPositive.hi = N3.frac (-52506261865) (34359738368) := by simp only [q11EdgeS005G031082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082E0LogValue.lo = N3.frac (-840100189841) (549755813888) := by simp only [q11EdgeS005G031082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082E0LogValue.hi = N3.frac (-52506261865) (34359738368) := by simp only [q11EdgeS005G031082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-840100189841 : Int) * 549755813888 = (-840100189841 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082E0LogPositive.lo = q11EdgeS005G031082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-52506261865 : Int) * 34359738368 = (-52506261865 : Int) * 34359738368 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082E0LogPositive.hi = q11EdgeS005G031082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082E0AtanMagnitude : Rat := ((18456321075330626639 : Rat) / 211271702365625000000)
def q11EdgeS005G031082E0AtanReduced : Rat := ((18456321075330626639 : Rat) / 211271702365625000000)
def q11EdgeS005G031082E0AtanRatio : Rat := ((18456321075330626639 : Rat) / 211271702365625000000)
def q11EdgeS005G031082E0AtanDown : Rat := ((48025692511 : Rat) / 549755813888)
def q11EdgeS005G031082E0AtanUp : Rat := ((96051385023 : Rat) / 1099511627776)
def q11EdgeS005G031082E0AtanIndex : Nat := 0
theorem q11EdgeS005G031082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082E0AtanArgument = q11EdgeS005G031082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082E0AtanArgument = N3.frac (-18456321075330626639) (211271702365625000000) := by simp only [q11EdgeS005G031082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-18456321075330626639 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082E0AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G031082E0AtanArgument) = N3.frac (18456321075330626639) (211271702365625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-18456321075330626639) (211271702365625000000))
  have hBridge8 : q11EdgeS005G031082E0AtanMagnitude = N3.frac (18456321075330626639) (211271702365625000000) := by simp only [q11EdgeS005G031082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (18456321075330626639 : Int) * 211271702365625000000 = (18456321075330626639 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G031082E0AtanArgument) = q11EdgeS005G031082E0AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G031082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082E0AtanMagnitude = q11EdgeS005G031082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G031082E0AtanMagnitude = N3.frac (18456321075330626639) (211271702365625000000) := by simp only [q11EdgeS005G031082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (18456321075330626639 : Int) * 1 ≤ (1 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G031082E0AtanReduced = N3.frac (18456321075330626639) (211271702365625000000) := by simp only [q11EdgeS005G031082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18456321075330626639 : Int) * 211271702365625000000 = (18456321075330626639 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082E0AtanMagnitude = q11EdgeS005G031082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G031082E0AtanIndex_exact : atIdx q11EdgeS005G031082E0AtanReduced = q11EdgeS005G031082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G031082E0AtanReduced = N3.frac (18456321075330626639) (211271702365625000000) := by simp only [q11EdgeS005G031082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (18456321075330626639 : Int) * 8 < (1 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G031082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G031082E0AtanIndex]
theorem q11EdgeS005G031082E0AtanRatio_exact : (q11EdgeS005G031082E0AtanReduced - (q11EdgeS005G031082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082E0AtanReduced * ((q11EdgeS005G031082E0AtanIndex : Rat) / 4)) = q11EdgeS005G031082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G031082E0AtanReduced = N3.frac (18456321075330626639) (211271702365625000000) := by simp only [q11EdgeS005G031082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G031082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G031082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G031082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((18456321075330626639 : Int) * 1 - (0 : Int) * 211271702365625000000) * (211271702365625000000 : Int) = (18456321075330626639 : Int) * 211271702365625000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082E0AtanReduced - ((q11EdgeS005G031082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (18456321075330626639) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18456321075330626639 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 211271702365625000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082E0AtanReduced * ((q11EdgeS005G031082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082E0AtanReduced * ((q11EdgeS005G031082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (18456321075330626639 : Int) * 1 * (211271702365625000000 : Int) = (18456321075330626639 : Int) * 211271702365625000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082E0AtanReduced - ((q11EdgeS005G031082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082E0AtanReduced * ((q11EdgeS005G031082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18456321075330626639) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082E0AtanRatio = N3.frac (18456321075330626639) (211271702365625000000) := by simp only [q11EdgeS005G031082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (18456321075330626639 : Int) * 211271702365625000000 = (18456321075330626639 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082E0AtanReduced - ((q11EdgeS005G031082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082E0AtanReduced * ((q11EdgeS005G031082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082E0AtanDown_exact : rdn q11EdgeS005G031082E0AtanRatio = q11EdgeS005G031082E0AtanDown := by
  have hBridge1 : q11EdgeS005G031082E0AtanRatio = N3.frac (18456321075330626639) (211271702365625000000) := by simp only [q11EdgeS005G031082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (211271702365625000000 : Nat) := by decide +kernel
  have hInt3 : (96051385022 : Int) * 211271702365625000000 ≤ (18456321075330626639 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (18456321075330626639 : Int) * 1099511627776 < ((96051385022 : Int)+1) * 211271702365625000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082E0AtanRatio) = N3.frac (96051385022) 1099511627776 := root129_rdn_cert (96051385022 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (96051385022 : Int) * 549755813888 = (48025692511 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082E0AtanRatio) = q11EdgeS005G031082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082E0AtanUp_exact : rup q11EdgeS005G031082E0AtanRatio = q11EdgeS005G031082E0AtanUp := by
  have hBridge1 : q11EdgeS005G031082E0AtanRatio = N3.frac (18456321075330626639) (211271702365625000000) := by simp only [q11EdgeS005G031082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (211271702365625000000 : Nat) := by decide +kernel
  have hInt3 : ((96051385023 : Int)-1) * 211271702365625000000 < (18456321075330626639 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (18456321075330626639 : Int) * 1099511627776 ≤ (96051385023 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082E0AtanRatio) = N3.frac (96051385023) 1099511627776 := root129_rup_cert (96051385023 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082E0AtanUp = N3.frac (96051385023) (1099511627776) := by simp only [q11EdgeS005G031082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (96051385023 : Int) * 1099511627776 = (96051385023 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082E0AtanRatio) = q11EdgeS005G031082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082E0AtanH0 : Rat := ((8715662757911902037005834107584516795472522955507698606487356160017487568229231569523051302143988075785166480051872988677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G031082E0AtanH1 : Rat := ((9593085375323810410443261980868490076483954427254032569636912344153654972602499917067078297585723 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G031082E0AtanH2 : Rat := ((19027968625379740798416768246360173958295962102086311595213012120364106117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G031082E0AtanH3 : Rat := ((8989700834975810358249627658283853313024250801599 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G031082E0AtanH4 : Rat := ((3303787799669780137075895 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G031082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082E0AtanP1 : Rat := ((2306467141161121485121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G031082E0AtanP2 : Rat := ((5319790673255956703307373951089596624384641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G031082E0AtanP3 : Rat := ((12269922385720264192504988241784055024637759235835062760662426561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G031082E0AtanP4 : Rat := ((28300172807261065094958306228227167674779826677470059966272013650874304446251916698881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G031082E0AtanP5 : Rat := ((65273418669129138722070220580881546114443709867979908334470918886423703135798299606716220309837486478849601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G031082E0AtanP6 : Rat := ((150550995351599259702980589411060800925880336313974924184334977706651982335023553420260431828897629255819234775090745668718286721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G031082E0AtanH6_exact : hsum (-q11EdgeS005G031082E0AtanDown ^ 2) 6 0 = q11EdgeS005G031082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge8 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (-2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082E0AtanH5_exact : hsum (-q11EdgeS005G031082E0AtanDown ^ 2) 5 1 = q11EdgeS005G031082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge8 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (-2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2306467141161121485121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH6)) = q11EdgeS005G031082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082E0AtanDown ^ 2) 5 0 q11EdgeS005G031082E0AtanH6 q11EdgeS005G031082E0AtanH5 q11EdgeS005G031082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_75a39cae4bca0e9c : q11EdgeS005G031082E0AtanH4 = N3.frac (3303787799669780137075895) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanH4_exact : hsum (-q11EdgeS005G031082E0AtanDown ^ 2) 4 2 = q11EdgeS005G031082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge8 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (-2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E0AtanH4 = N3.frac (3303787799669780137075895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75a39cae4bca0e9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2306467141161121485121 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2306467141161121485121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH5) = N3.frac (-2306467141161121485121) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2306467141161121485121 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303787799669780137075895 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH5)) = N3.frac (3303787799669780137075895) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303787799669780137075895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303787799669780137075895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH5)) = q11EdgeS005G031082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082E0AtanDown ^ 2) 4 1 q11EdgeS005G031082E0AtanH5 q11EdgeS005G031082E0AtanH4 q11EdgeS005G031082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_29dbb446897e3cba : q11EdgeS005G031082E0AtanH3 = N3.frac (8989700834975810358249627658283853313024250801599) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanH3_exact : hsum (-q11EdgeS005G031082E0AtanDown ^ 2) 3 3 = q11EdgeS005G031082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge8 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (-2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E0AtanH3 = N3.frac (8989700834975810358249627658283853313024250801599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29dbb446897e3cba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082E0AtanH4 = N3.frac (3303787799669780137075895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75a39cae4bca0e9c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2306467141161121485121 : Int) * (3303787799669780137075895 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7620078001307349733667463449735410156690258295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH4) = N3.frac (-7620078001307349733667463449735410156690258295) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7620078001307349733667463449735410156690258295 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8989700834975810358249627658283853313024250801599 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH4)) = N3.frac (8989700834975810358249627658283853313024250801599) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8989700834975810358249627658283853313024250801599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8989700834975810358249627658283853313024250801599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH4)) = q11EdgeS005G031082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082E0AtanDown ^ 2) 3 2 q11EdgeS005G031082E0AtanH4 q11EdgeS005G031082E0AtanH3 q11EdgeS005G031082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_43a7faa1e06606f8 : q11EdgeS005G031082E0AtanH2 = N3.frac (19027968625379740798416768246360173958295962102086311595213012120364106117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanH2_exact : hsum (-q11EdgeS005G031082E0AtanDown ^ 2) 2 4 = q11EdgeS005G031082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge8 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (-2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E0AtanH2 = N3.frac (19027968625379740798416768246360173958295962102086311595213012120364106117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_43a7faa1e06606f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082E0AtanH3 = N3.frac (8989700834975810358249627658283853313024250801599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29dbb446897e3cba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2306467141161121485121 : Int) * (8989700834975810358249627658283853313024250801599 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-20734449584740404070475000774348119179702393753999987139501005601508479 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH3) = N3.frac (-20734449584740404070475000774348119179702393753999987139501005601508479) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-20734449584740404070475000774348119179702393753999987139501005601508479 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19027968625379740798416768246360173958295962102086311595213012120364106117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH3)) = N3.frac (19027968625379740798416768246360173958295962102086311595213012120364106117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19027968625379740798416768246360173958295962102086311595213012120364106117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19027968625379740798416768246360173958295962102086311595213012120364106117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH3)) = q11EdgeS005G031082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082E0AtanDown ^ 2) 2 3 q11EdgeS005G031082E0AtanH3 q11EdgeS005G031082E0AtanH2 q11EdgeS005G031082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_73fb2f8b17f2e198 : q11EdgeS005G031082E0AtanH1 = N3.frac (9593085375323810410443261980868490076483954427254032569636912344153654972602499917067078297585723) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanH1_exact : hsum (-q11EdgeS005G031082E0AtanDown ^ 2) 1 5 = q11EdgeS005G031082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge8 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (-2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E0AtanH1 = N3.frac (9593085375323810410443261980868490076483954427254032569636912344153654972602499917067078297585723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_73fb2f8b17f2e198
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082E0AtanH2 = N3.frac (19027968625379740798416768246360173958295962102086311595213012120364106117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_43a7faa1e06606f8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2306467141161121485121 : Int) * (19027968625379740798416768246360173958295962102086311595213012120364106117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-43887384397483125362402357513668878071216366972271919772591784888000430821874439481832680585157 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH2) = N3.frac (-43887384397483125362402357513668878071216366972271919772591784888000430821874439481832680585157) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-43887384397483125362402357513668878071216366972271919772591784888000430821874439481832680585157 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9593085375323810410443261980868490076483954427254032569636912344153654972602499917067078297585723 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH2)) = N3.frac (9593085375323810410443261980868490076483954427254032569636912344153654972602499917067078297585723) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9593085375323810410443261980868490076483954427254032569636912344153654972602499917067078297585723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9593085375323810410443261980868490076483954427254032569636912344153654972602499917067078297585723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH2)) = q11EdgeS005G031082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082E0AtanDown ^ 2) 1 4 q11EdgeS005G031082E0AtanH2 q11EdgeS005G031082E0AtanH1 q11EdgeS005G031082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_88a4d99a9495e2f3 : q11EdgeS005G031082E0AtanH0 = N3.frac (8715662757911902037005834107584516795472522955507698606487356160017487568229231569523051302143988075785166480051872988677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanH0_exact : hsum (-q11EdgeS005G031082E0AtanDown ^ 2) 0 6 = q11EdgeS005G031082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge8 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (-2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E0AtanH0 = N3.frac (8715662757911902037005834107584516795472522955507698606487356160017487568229231569523051302143988075785166480051872988677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_88a4d99a9495e2f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082E0AtanH1 = N3.frac (9593085375323810410443261980868490076483954427254032569636912344153654972602499917067078297585723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_73fb2f8b17f2e198
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2306467141161121485121 : Int) * (9593085375323810410443261980868490076483954427254032569636912344153654972602499917067078297585723 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-22126136200537673109165825023331001941960025110718846596857385308043691817989855664176382539290816720111343078566527483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH1) = N3.frac (-22126136200537673109165825023331001941960025110718846596857385308043691817989855664176382539290816720111343078566527483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-22126136200537673109165825023331001941960025110718846596857385308043691817989855664176382539290816720111343078566527483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8715662757911902037005834107584516795472522955507698606487356160017487568229231569523051302143988075785166480051872988677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH1)) = N3.frac (8715662757911902037005834107584516795472522955507698606487356160017487568229231569523051302143988075785166480051872988677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8715662757911902037005834107584516795472522955507698606487356160017487568229231569523051302143988075785166480051872988677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8715662757911902037005834107584516795472522955507698606487356160017487568229231569523051302143988075785166480051872988677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082E0AtanDown ^ 2)) * q11EdgeS005G031082E0AtanH1)) = q11EdgeS005G031082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082E0AtanDown ^ 2) 0 5 q11EdgeS005G031082E0AtanH1 q11EdgeS005G031082E0AtanH0 q11EdgeS005G031082E0AtanH1_exact hBridge33
theorem q11EdgeS005G031082E0AtanP0_exact : (q11EdgeS005G031082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G031082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3f9309e0dba17d1f : q11EdgeS005G031082E0AtanP1 = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanP1_exact : (q11EdgeS005G031082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G031082E0AtanP1 = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3f9309e0dba17d1f
  have hBridge2 : q11EdgeS005G031082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge10 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2306467141161121485121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082E0AtanP0 * (q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2306467141161121485121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2306467141161121485121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082E0AtanP0 * (q11EdgeS005G031082E0AtanDown ^ 2)) = q11EdgeS005G031082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E0AtanDown ^ 2) 0 q11EdgeS005G031082E0AtanP0 q11EdgeS005G031082E0AtanP1 q11EdgeS005G031082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_52ac944cc9abed85 : q11EdgeS005G031082E0AtanP2 = N3.frac (5319790673255956703307373951089596624384641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanP2_exact : (q11EdgeS005G031082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G031082E0AtanP2 = N3.frac (5319790673255956703307373951089596624384641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_52ac944cc9abed85
  have hBridge2 : q11EdgeS005G031082E0AtanP1 = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3f9309e0dba17d1f
  have hBridge3 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge10 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2306467141161121485121 : Int) * (2306467141161121485121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5319790673255956703307373951089596624384641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082E0AtanP1 * (q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (5319790673255956703307373951089596624384641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5319790673255956703307373951089596624384641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5319790673255956703307373951089596624384641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082E0AtanP1 * (q11EdgeS005G031082E0AtanDown ^ 2)) = q11EdgeS005G031082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E0AtanDown ^ 2) 1 q11EdgeS005G031082E0AtanP1 q11EdgeS005G031082E0AtanP2 q11EdgeS005G031082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a400ddc695ca385a : q11EdgeS005G031082E0AtanP3 = N3.frac (12269922385720264192504988241784055024637759235835062760662426561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanP3_exact : (q11EdgeS005G031082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G031082E0AtanP3 = N3.frac (12269922385720264192504988241784055024637759235835062760662426561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a400ddc695ca385a
  have hBridge2 : q11EdgeS005G031082E0AtanP2 = N3.frac (5319790673255956703307373951089596624384641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_52ac944cc9abed85
  have hBridge3 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge10 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5319790673255956703307373951089596624384641 : Int) * (2306467141161121485121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12269922385720264192504988241784055024637759235835062760662426561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082E0AtanP2 * (q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (12269922385720264192504988241784055024637759235835062760662426561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12269922385720264192504988241784055024637759235835062760662426561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12269922385720264192504988241784055024637759235835062760662426561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082E0AtanP2 * (q11EdgeS005G031082E0AtanDown ^ 2)) = q11EdgeS005G031082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E0AtanDown ^ 2) 2 q11EdgeS005G031082E0AtanP2 q11EdgeS005G031082E0AtanP3 q11EdgeS005G031082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7315f7db2adb27d : q11EdgeS005G031082E0AtanP4 = N3.frac (28300172807261065094958306228227167674779826677470059966272013650874304446251916698881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanP4_exact : (q11EdgeS005G031082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G031082E0AtanP4 = N3.frac (28300172807261065094958306228227167674779826677470059966272013650874304446251916698881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f7315f7db2adb27d
  have hBridge2 : q11EdgeS005G031082E0AtanP3 = N3.frac (12269922385720264192504988241784055024637759235835062760662426561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a400ddc695ca385a
  have hBridge3 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge10 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12269922385720264192504988241784055024637759235835062760662426561 : Int) * (2306467141161121485121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (28300172807261065094958306228227167674779826677470059966272013650874304446251916698881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082E0AtanP3 * (q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (28300172807261065094958306228227167674779826677470059966272013650874304446251916698881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28300172807261065094958306228227167674779826677470059966272013650874304446251916698881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (28300172807261065094958306228227167674779826677470059966272013650874304446251916698881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082E0AtanP3 * (q11EdgeS005G031082E0AtanDown ^ 2)) = q11EdgeS005G031082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E0AtanDown ^ 2) 3 q11EdgeS005G031082E0AtanP3 q11EdgeS005G031082E0AtanP4 q11EdgeS005G031082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0168efa2fb0c8d7a : q11EdgeS005G031082E0AtanP5 = N3.frac (65273418669129138722070220580881546114443709867979908334470918886423703135798299606716220309837486478849601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanP5_exact : (q11EdgeS005G031082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G031082E0AtanP5 = N3.frac (65273418669129138722070220580881546114443709867979908334470918886423703135798299606716220309837486478849601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0168efa2fb0c8d7a
  have hBridge2 : q11EdgeS005G031082E0AtanP4 = N3.frac (28300172807261065094958306228227167674779826677470059966272013650874304446251916698881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f7315f7db2adb27d
  have hBridge3 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge10 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28300172807261065094958306228227167674779826677470059966272013650874304446251916698881 : Int) * (2306467141161121485121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (65273418669129138722070220580881546114443709867979908334470918886423703135798299606716220309837486478849601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082E0AtanP4 * (q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (65273418669129138722070220580881546114443709867979908334470918886423703135798299606716220309837486478849601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65273418669129138722070220580881546114443709867979908334470918886423703135798299606716220309837486478849601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (65273418669129138722070220580881546114443709867979908334470918886423703135798299606716220309837486478849601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082E0AtanP4 * (q11EdgeS005G031082E0AtanDown ^ 2)) = q11EdgeS005G031082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E0AtanDown ^ 2) 4 q11EdgeS005G031082E0AtanP4 q11EdgeS005G031082E0AtanP5 q11EdgeS005G031082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d5743cb10994c6ac : q11EdgeS005G031082E0AtanP6 = N3.frac (150550995351599259702980589411060800925880336313974924184334977706651982335023553420260431828897629255819234775090745668718286721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanP6_exact : (q11EdgeS005G031082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G031082E0AtanP6 = N3.frac (150550995351599259702980589411060800925880336313974924184334977706651982335023553420260431828897629255819234775090745668718286721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d5743cb10994c6ac
  have hBridge2 : q11EdgeS005G031082E0AtanP5 = N3.frac (65273418669129138722070220580881546114443709867979908334470918886423703135798299606716220309837486478849601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0168efa2fb0c8d7a
  have hBridge3 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48025692511 : Int) * (48025692511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2306467141161121485121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E0AtanDown ^ 2) = (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanDown) := pow_two q11EdgeS005G031082E0AtanDown
  have hBridge10 : (q11EdgeS005G031082E0AtanDown ^ 2) = N3.frac (2306467141161121485121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65273418669129138722070220580881546114443709867979908334470918886423703135798299606716220309837486478849601 : Int) * (2306467141161121485121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (150550995351599259702980589411060800925880336313974924184334977706651982335023553420260431828897629255819234775090745668718286721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082E0AtanP5 * (q11EdgeS005G031082E0AtanDown ^ 2)) = N3.frac (150550995351599259702980589411060800925880336313974924184334977706651982335023553420260431828897629255819234775090745668718286721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150550995351599259702980589411060800925880336313974924184334977706651982335023553420260431828897629255819234775090745668718286721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (150550995351599259702980589411060800925880336313974924184334977706651982335023553420260431828897629255819234775090745668718286721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082E0AtanP5 * (q11EdgeS005G031082E0AtanDown ^ 2)) = q11EdgeS005G031082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E0AtanDown ^ 2) 5 q11EdgeS005G031082E0AtanP5 q11EdgeS005G031082E0AtanP6 q11EdgeS005G031082E0AtanP5_exact hBridge19
def q11EdgeS005G031082E0AtanSeries : QI := ⟨((1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Rat) / (45045 * 2 ^ 507)), ((1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G031082E0AtanShifted : QI := ⟨((1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Rat) / (45045 * 2 ^ 507)), ((1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G031082E0AtanPositive : QI := ⟨((1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Rat) / (45045 * 2 ^ 507)), ((1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G031082E0AtanValue : QI := ⟨((-47904080165 : Rat) / 549755813888), ((-11976020041 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_9fdb7f0ccb0fe891 : q11EdgeS005G031082E0AtanSeries.lo = N3.frac (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c9134b0a49a0b01 : q11EdgeS005G031082E0AtanSeries.hi = N3.frac (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanSeries_exact : atser q11EdgeS005G031082E0AtanRatio = q11EdgeS005G031082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082E0AtanRatio q11EdgeS005G031082E0AtanDown q11EdgeS005G031082E0AtanUp q11EdgeS005G031082E0AtanH0 q11EdgeS005G031082E0AtanP6 q11EdgeS005G031082E0AtanSeries
    q11EdgeS005G031082E0AtanDown_exact q11EdgeS005G031082E0AtanUp_exact q11EdgeS005G031082E0AtanH0_exact q11EdgeS005G031082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E0AtanDown = N3.frac (48025692511) (549755813888) := by simp only [q11EdgeS005G031082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082E0AtanUp = N3.frac (96051385023) (1099511627776) := by simp only [q11EdgeS005G031082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082E0AtanH0 = N3.frac (8715662757911902037005834107584516795472522955507698606487356160017487568229231569523051302143988075785166480051872988677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_88a4d99a9495e2f3
  have hBridge7 : q11EdgeS005G031082E0AtanP6 = N3.frac (150550995351599259702980589411060800925880336313974924184334977706651982335023553420260431828897629255819234775090745668718286721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d5743cb10994c6ac
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (48025692511 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G031082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (48025692511 : Int) * (8715662757911902037005834107584516795472522955507698606487356160017487568229231569523051302143988075785166480051872988677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (418575739641051239656396731963930096563878464410601667168424956750341570334542208119727980763245326374908970265915467483828186697947 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanH0) = N3.frac (418575739641051239656396731963930096563878464410601667168424956750341570334542208119727980763245326374908970265915467483828186697947) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48025692511 : Int) * (150550995351599259702980589411060800925880336313974924184334977706651982335023553420260431828897629255819234775090745668718286721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7230315809980896378590578977257148607591713133796226861041409122361708062910444962504009856554714906736852326707826393607569509545480446431 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanP6) = N3.frac (7230315809980896378590578977257148607591713133796226861041409122361708062910444962504009856554714906736852326707826393607569509545480446431) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7230315809980896378590578977257148607591713133796226861041409122361708062910444962504009856554714906736852326707826393607569509545480446431 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7230315809980896378590578977257148607591713133796226861041409122361708062910444962504009856554714906736852326707826393607569509545480446431 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanP6) / (13 : Rat)) = N3.frac (7230315809980896378590578977257148607591713133796226861041409122361708062910444962504009856554714906736852326707826393607569509545480446431) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((418575739641051239656396731963930096563878464410601667168424956750341570334542208119727980763245326374908970265915467483828186697947 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7230315809980896378590578977257148607591713133796226861041409122361708062910444962504009856554714906736852326707826393607569509545480446431 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanH0) - ((q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanP6) / (13 : Rat))) = N3.frac (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((418575739641051239656396731963930096563878464410601667168424956750341570334542208119727980763245326374908970265915467483828186697947 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7230315809980896378590578977257148607591713133796226861041409122361708062910444962504009856554714906736852326707826393607569509545480446431 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1644587812128186919367370546260759289356050193650595232506709945768986085312542681892185749002741616490372398778017282742478515800245386877822443534756000599 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanH0) + ((q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanP6) / (13 : Rat))) = N3.frac (1644587812128186919367370546260759289356050193650595232506709945768986085312542681892185749002741616490372398778017282742478515800245386877822443534756000599) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((96051385023 : Int) * 549755813888 - (48025692511 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082E0AtanUp - q11EdgeS005G031082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1644587812128186919367370546260759289356050193650595232506709945768986085312542681892185749002741616490372398778017282742478515800245386877822443534756000599 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanH0) + ((q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G031082E0AtanUp - q11EdgeS005G031082E0AtanDown)) = N3.frac (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G031082E0AtanSeries.lo = N3.frac (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fdb7f0ccb0fe891
  have hBridge52 : q11EdgeS005G031082E0AtanSeries.hi = N3.frac (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c9134b0a49a0b01
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanH0) - ((q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanP6) / (13 : Rat))) = q11EdgeS005G031082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanH0) + ((q11EdgeS005G031082E0AtanDown * q11EdgeS005G031082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G031082E0AtanUp - q11EdgeS005G031082E0AtanDown)) = q11EdgeS005G031082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6dbf4c2005e685f0 : q11EdgeS005G031082E0AtanShifted.lo = N3.frac (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55a786dfa20f9159 : q11EdgeS005G031082E0AtanShifted.hi = N3.frac (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanShifted_exact : atanS q11EdgeS005G031082E0AtanReduced = q11EdgeS005G031082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082E0AtanReduced q11EdgeS005G031082E0AtanRatio q11EdgeS005G031082E0AtanIndex q11EdgeS005G031082E0AtanSeries q11EdgeS005G031082E0AtanShifted
    q11EdgeS005G031082E0AtanIndex_exact q11EdgeS005G031082E0AtanRatio_exact q11EdgeS005G031082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E0AtanSeries.lo = N3.frac (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fdb7f0ccb0fe891
  have hBridge5 : q11EdgeS005G031082E0AtanSeries.hi = N3.frac (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c9134b0a49a0b01
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G031082E0AtanSeries.lo) = N3.frac (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G031082E0AtanSeries.hi) = N3.frac (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G031082E0AtanShifted.lo = N3.frac (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6dbf4c2005e685f0
  have hBridge17 : q11EdgeS005G031082E0AtanShifted.hi = N3.frac (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55a786dfa20f9159
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G031082E0AtanSeries.lo) = q11EdgeS005G031082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G031082E0AtanSeries.hi) = q11EdgeS005G031082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G031082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_84527db43b9dc5d7 : q11EdgeS005G031082E0AtanPositive.lo = N3.frac (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_863c8675b5f2eb7f : q11EdgeS005G031082E0AtanPositive.hi = N3.frac (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E0AtanPositive_exact : atanP q11EdgeS005G031082E0AtanMagnitude = q11EdgeS005G031082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082E0AtanMagnitude q11EdgeS005G031082E0AtanReduced q11EdgeS005G031082E0AtanShifted q11EdgeS005G031082E0AtanPositive
    q11EdgeS005G031082E0AtanReduced_exact q11EdgeS005G031082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E0AtanMagnitude = N3.frac (18456321075330626639) (211271702365625000000) := by simp only [q11EdgeS005G031082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (18456321075330626639 : Int) * 1 ≤ (1 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082E0AtanShifted.lo = N3.frac (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6dbf4c2005e685f0
  have hBridge10 : q11EdgeS005G031082E0AtanShifted.hi = N3.frac (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55a786dfa20f9159
  have hBridge11 : q11EdgeS005G031082E0AtanPositive.lo = N3.frac (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84527db43b9dc5d7
  have hBridge12 : q11EdgeS005G031082E0AtanPositive.hi = N3.frac (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_863c8675b5f2eb7f
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G031082E0AtanShifted.lo = q11EdgeS005G031082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G031082E0AtanShifted.hi = q11EdgeS005G031082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G031082E0AtanValue_exact : atanI q11EdgeS005G031082E0AtanArgument = q11EdgeS005G031082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082E0AtanArgument q11EdgeS005G031082E0AtanMagnitude q11EdgeS005G031082E0AtanPositive q11EdgeS005G031082E0AtanValue
    q11EdgeS005G031082E0AtanMagnitude_exact q11EdgeS005G031082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E0AtanArgument = N3.frac (-18456321075330626639) (211271702365625000000) := by simp only [q11EdgeS005G031082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-18456321075330626639 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082E0AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082E0AtanPositive.lo = N3.frac (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84527db43b9dc5d7
  have hBridge10 : q11EdgeS005G031082E0AtanPositive.hi = N3.frac (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_863c8675b5f2eb7f
  have hBridge11 : (-q11EdgeS005G031082E0AtanPositive.hi) = N3.frac (-1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359) (((45045 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (-95808160330 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) ≤ (-1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12884363894149492535081185001410245164904500253899733381404379225890943534818361252281674835290986701487933305416132502639107579208049303464952525928546697216 rfl
  have hInt14 : (-1644587812145352344593076585086758318557226118484878143070228454739988371109213198246572509544528626794632041825001462931976045259269490157177123809612182359 : Int) * 1099511627776 < ((-95808160330 : Int)+1) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5989220737233766413366063624970452922980125789493527859206802812623020863139855109282088532238018451646363102459188252382996909893954860386206965305173868543 rfl
  have hBridge15 : (rdn (-q11EdgeS005G031082E0AtanPositive.hi)) = N3.frac (-95808160330) 1099511627776 := root129_rdn_cert (-95808160330 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G031082E0AtanPositive.lo) = N3.frac (-1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769) (((45045 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : ((-95808160328 : Int)-1) * ((45045 * 2 ^ 507 : Nat) : Int) < (-1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12939456121147069373044070838972485253656910143805848062801074585780437606370718656650823070405778527840608275730592134878463901024549544491578668827642167295 rfl
  have hInt19 : (-1644587812128136813278807378648855656643737801610744621934692737916839068347324715255309779619151463702066474603713596355854430563337686421121293355262233769 : Int) * 1099511627776 ≤ (-95808160328 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5934128510236189575403177787408212834227715899587413177810107452733526791587497704912940297123226625293688132144728620143640588077454619359580822406078398464 rfl
  have hBridge20 : (rup (-q11EdgeS005G031082E0AtanPositive.lo)) = N3.frac (-95808160328) 1099511627776 := root129_rup_cert (-95808160328 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082E0AtanValue.lo = N3.frac (-47904080165) (549755813888) := by simp only [q11EdgeS005G031082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G031082E0AtanValue.hi = N3.frac (-11976020041) (137438953472) := by simp only [q11EdgeS005G031082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-95808160330 : Int) * 549755813888 = (-47904080165 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G031082E0AtanPositive.hi)) = q11EdgeS005G031082E0AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-95808160328 : Int) * 137438953472 = (-11976020041 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G031082E0AtanPositive.lo)) = q11EdgeS005G031082E0AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G031082E0 : EV := ⟨⟨((8541438877 : Rat) / 274877906944), ((17082877755 : Rat) / 549755813888)⟩, ⟨((-840100189841 : Rat) / 1099511627776), ((-52506261865 : Rat) / 68719476736)⟩, ⟨((-47904080165 : Rat) / 549755813888), ((-11976020041 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G031082E0AtU_exact : edge q11EdgeS005G031082E0U q11EdgeS005G031082Y = q11EdgeS005G031082E0 := by
  refine q11Edge082_exact q11EdgeS005G031082E0U q11EdgeS005G031082Y q11EdgeS005G031082E0LogArgument q11EdgeS005G031082E0AtanArgument q11EdgeS005G031082E0LogValue q11EdgeS005G031082E0AtanValue q11EdgeS005G031082E0
    q11EdgeS005G031082E0LogArgument_exact q11EdgeS005G031082E0AtanArgument_exact q11EdgeS005G031082E0LogValue_exact q11EdgeS005G031082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E0U = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (455325664616049445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-18456321075330626639 : Int) * 1 < (0 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G031082E0U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082E0LogValue.lo = N3.frac (-840100189841) (549755813888) := by simp only [q11EdgeS005G031082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082E0LogValue.hi = N3.frac (-52506261865) (34359738368) := by simp only [q11EdgeS005G031082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-840100189841 : Int) * (1099511627776 : Int) = (-840100189841 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.lo) = N3.frac (-840100189841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-52506261865 : Int) * (68719476736 : Int) = (-52506261865 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.hi) = N3.frac (-52506261865) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082E0AtanValue.lo = N3.frac (-47904080165) (549755813888) := by simp only [q11EdgeS005G031082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082E0AtanValue.hi = N3.frac (-11976020041) (137438953472) := by simp only [q11EdgeS005G031082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-52506261865 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-121225738601 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.hi) - (1 : Rat)) = N3.frac (-121225738601) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (31289741416886348207903211520000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-18456321075330626639 : Int) * (-121225738601 : Int) * (31289741416886348207903211520000 : Int) = (2237381154214157774588941192039 : Int) * 455325664616049445000 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.hi) - (1 : Rat))) = N3.frac (2237381154214157774588941192039) (31289741416886348207903211520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (-47904080165 : Int) * (6257948283377269641580642304 : Int) = (-253019414167973003508203125 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082E0AtanValue.lo) = N3.frac (-253019414167973003508203125) (6257948283377269641580642304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (31289741416886348207903211520000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (31289741416886348207903211520000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2237381154214157774588941192039 : Int) * 6257948283377269641580642304 + (-253019414167973003508203125 : Int) * 31289741416886348207903211520000) * (31289741416886348207903211520000 : Int) = (972284083374292757047925567039 : Int) * 31289741416886348207903211520000 * 6257948283377269641580642304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082E0AtanValue.lo)) = N3.frac (972284083374292757047925567039) (31289741416886348207903211520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-840100189841 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1939611817617 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1939611817617) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-18456321075330626639 : Int) * (-1939611817617 : Int) * (500635862670181571326451384320000 : Int) = (35798098467444980714498389699263 : Int) * 455325664616049445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.lo) - (1 : Rat))) = N3.frac (35798098467444980714498389699263) (500635862670181571326451384320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (-11976020041 : Int) * (1564487070844317410395160576 : Int) = (-63254853540672802737265625 : Int) * 91065132923209889 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082E0AtanValue.hi) = N3.frac (-63254853540672802737265625) (1564487070844317410395160576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((35798098467444980714498389699263 : Int) * 1564487070844317410395160576 + (-63254853540672802737265625 : Int) * 500635862670181571326451384320000) * (500635862670181571326451384320000 : Int) = (15556545334429683838573389699263 : Int) * 500635862670181571326451384320000 * 1564487070844317410395160576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082E0AtanValue.hi)) = N3.frac (15556545334429683838573389699263) (500635862670181571326451384320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (31289741416886348207903211520000 : Nat) := by decide +kernel
  have hInt79 : (34165755508 : Int) * 31289741416886348207903211520000 ≤ (972284083374292757047925567039 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (972284083374292757047925567039 : Int) * 1099511627776 < ((34165755508 : Int)+1) * 31289741416886348207903211520000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082E0AtanValue.lo))) = N3.frac (34165755508) 1099511627776 := root129_rdn_cert (34165755508 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (500635862670181571326451384320000 : Nat) := by decide +kernel
  have hInt83 : ((34165755510 : Int)-1) * 500635862670181571326451384320000 < (15556545334429683838573389699263 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (15556545334429683838573389699263 : Int) * 1099511627776 ≤ (34165755510 : Int) * 500635862670181571326451384320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082E0AtanValue.hi))) = N3.frac (34165755510) 1099511627776 := root129_rup_cert (34165755510 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082E0.g.lo = N3.frac (8541438877) (274877906944) := by simp only [q11EdgeS005G031082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (34165755508 : Int) * 274877906944 = (8541438877 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082E0AtanValue.lo))) = q11EdgeS005G031082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082E0.g.hi = N3.frac (17082877755) (549755813888) := by simp only [q11EdgeS005G031082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (34165755510 : Int) * 549755813888 = (17082877755 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082E0AtanValue.hi))) = q11EdgeS005G031082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082E0.l.lo = N3.frac (-840100189841) (1099511627776) := by simp only [q11EdgeS005G031082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-840100189841 : Int) * 1099511627776 = (-840100189841 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.lo) = q11EdgeS005G031082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082E0.l.hi = N3.frac (-52506261865) (68719476736) := by simp only [q11EdgeS005G031082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-52506261865 : Int) * 68719476736 = (-52506261865 : Int) * 68719476736 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E0LogValue.hi) = q11EdgeS005G031082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082E0.a.lo = N3.frac (-47904080165) (549755813888) := by simp only [q11EdgeS005G031082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-47904080165 : Int) * 549755813888 = (-47904080165 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082E0AtanValue.lo = q11EdgeS005G031082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082E0.a.hi = N3.frac (-11976020041) (137438953472) := by simp only [q11EdgeS005G031082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-11976020041 : Int) * 137438953472 = (-11976020041 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082E0AtanValue.hi = q11EdgeS005G031082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082E0_exact : edge (q11EdgeS005G031082X) q11EdgeS005G031082Y = q11EdgeS005G031082E0 := by
  rw [q11EdgeS005G031082E0U_exact]
  exact q11EdgeS005G031082E0AtU_exact

end Li2Lean.P0.Q11Data
end
