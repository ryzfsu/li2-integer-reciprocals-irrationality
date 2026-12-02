/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G002.Coordinates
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

def q11EdgeS005G002082P01U : Rat := ((269901096228154234927 : Rat) / 246701549451343802500)
def q11EdgeS005G002082P01LogArgument : Rat := ((146961753382314377600083477399124706695329 : Rat) / 60861654501693831620311373055159006250000)
def q11EdgeS005G002082P01AtanArgument : Rat := ((269901096228154234927 : Rat) / 272240980818750000000)
theorem q11EdgeS005G002082P01U_exact : q11EdgeS005G002082X - pinnedEdge 1 = q11EdgeS005G002082P01U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 32 - (12 : Int) * 493403098902687605000) * (246701549451343802500 : Int) = (269901096228154234927 : Int) * 493403098902687605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X - pinnedEdge 1) = N3.frac (269901096228154234927) (246701549451343802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082P01U = N3.frac (269901096228154234927) (246701549451343802500) := by simp only [q11EdgeS005G002082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (269901096228154234927 : Int) * 246701549451343802500 = (269901096228154234927 : Int) * 246701549451343802500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X - pinnedEdge 1) = q11EdgeS005G002082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082P01LogArgument_exact : q11EdgeS005G002082P01U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082P01LogArgument := by
  have hBridge1 : q11EdgeS005G002082P01U = N3.frac (269901096228154234927) (246701549451343802500) := by simp only [q11EdgeS005G002082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (269901096228154234927 : Int) * (269901096228154234927 : Int) * (60861654501693831620311373055159006250000 : Int) = (72846601745159372179731914899124706695329 : Int) * 246701549451343802500 * 246701549451343802500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P01U * q11EdgeS005G002082P01U) = N3.frac (72846601745159372179731914899124706695329) (60861654501693831620311373055159006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01U ^ 2) = (q11EdgeS005G002082P01U * q11EdgeS005G002082P01U) := pow_two q11EdgeS005G002082P01U
  have hBridge8 : (q11EdgeS005G002082P01U ^ 2) = N3.frac (72846601745159372179731914899124706695329) (60861654501693831620311373055159006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9737864720271013059249819688825441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (108896392327500000 : Int) * (108896392327500000 : Int) * (9737864720271013059249819688825441 : Int) = (11858424261944800867256250000000000 : Int) * 98680619780537521 * 98680619780537521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G002082Y * q11EdgeS005G002082Y) = N3.frac (11858424261944800867256250000000000) (9737864720271013059249819688825441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G002082Y ^ 2) = (q11EdgeS005G002082Y * q11EdgeS005G002082Y) := pow_two q11EdgeS005G002082Y
  have hBridge16 : (q11EdgeS005G002082Y ^ 2) = N3.frac (11858424261944800867256250000000000) (9737864720271013059249819688825441) := hBridge15.trans hBridge14
  have hInt17 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9737864720271013059249819688825441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((72846601745159372179731914899124706695329 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 60861654501693831620311373055159006250000) * (60861654501693831620311373055159006250000 : Int) = (146961753382314377600083477399124706695329 : Int) * 60861654501693831620311373055159006250000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082P01U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (146961753382314377600083477399124706695329) (60861654501693831620311373055159006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082P01LogArgument = N3.frac (146961753382314377600083477399124706695329) (60861654501693831620311373055159006250000) := by simp only [q11EdgeS005G002082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (146961753382314377600083477399124706695329 : Int) * 60861654501693831620311373055159006250000 = (146961753382314377600083477399124706695329 : Int) * 60861654501693831620311373055159006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082P01U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082P01AtanArgument_exact : q11EdgeS005G002082P01U / q11EdgeS005G002082Y = q11EdgeS005G002082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G002082P01U = N3.frac (269901096228154234927) (246701549451343802500) := by simp only [q11EdgeS005G002082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (269901096228154234927 : Int) * 98680619780537521 * (272240980818750000000 : Int) = (269901096228154234927 : Int) * 246701549451343802500 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P01U / q11EdgeS005G002082Y) = N3.frac (269901096228154234927) (272240980818750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082P01AtanArgument = N3.frac (269901096228154234927) (272240980818750000000) := by simp only [q11EdgeS005G002082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (269901096228154234927 : Int) * 272240980818750000000 = (269901096228154234927 : Int) * 272240980818750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P01U / q11EdgeS005G002082Y) = q11EdgeS005G002082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082P01LogK : Int := 1
def q11EdgeS005G002082P01LogDown : Rat := ((663743690527 : Rat) / 549755813888)
def q11EdgeS005G002082P01LogUp : Rat := ((1327487381055 : Rat) / 1099511627776)
def q11EdgeS005G002082P01LogY : Rat := ((113987876639 : Rat) / 1213499504415)
theorem q11EdgeS005G002082P01LogK_exact : logRed q11EdgeS005G002082P01LogArgument = q11EdgeS005G002082P01LogK := by
  have hBridge1 : q11EdgeS005G002082P01LogArgument = N3.frac (146961753382314377600083477399124706695329) (60861654501693831620311373055159006250000) := by simp only [q11EdgeS005G002082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (60861654501693831620311373055159006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1924453144092183401299507003567278298769 : Int) * 146961753382314377600083477399124706695329 + (-4646949062977310664398017882397111071699 : Int) * 60861654501693831620311373055159006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082P01LogArgument.num = (146961753382314377600083477399124706695329 : Int) ∧ q11EdgeS005G002082P01LogArgument.den = (60861654501693831620311373055159006250000 : Nat) := N3.canonical hInt2 (1924453144092183401299507003567278298769) (-4646949062977310664398017882397111071699) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 146961753382314377600083477399124706695329 := by decide +kernel
  have hInt6 : (146961753382314377600083477399124706695329 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 146961753382314377600083477399124706695329 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 60861654501693831620311373055159006250000 := by decide +kernel
  have hInt9 : (60861654501693831620311373055159006250000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 60861654501693831620311373055159006250000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (121723309003387663240622746110318012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (146961753382314377600083477399124706695329 : Int) * 1 * (121723309003387663240622746110318012500000 : Int) = (146961753382314377600083477399124706695329 : Int) * 60861654501693831620311373055159006250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P01LogArgument / pow2z (1 : Int)) = N3.frac (146961753382314377600083477399124706695329) (121723309003387663240622746110318012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (121723309003387663240622746110318012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (146961753382314377600083477399124706695329 : Int) * 3 ≤ (4 : Int) * 121723309003387663240622746110318012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (121723309003387663240622746110318012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 121723309003387663240622746110318012500000 ≤ (146961753382314377600083477399124706695329 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 146961753382314377600083477399124706695329 : Int) - (Nat.log2 60861654501693831620311373055159006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G002082P01LogDown_exact : rdn (q11EdgeS005G002082P01LogArgument / pow2z q11EdgeS005G002082P01LogK) = q11EdgeS005G002082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P01LogArgument = N3.frac (146961753382314377600083477399124706695329) (60861654501693831620311373055159006250000) := by simp only [q11EdgeS005G002082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (121723309003387663240622746110318012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (146961753382314377600083477399124706695329 : Int) * 1 * (121723309003387663240622746110318012500000 : Int) = (146961753382314377600083477399124706695329 : Int) * 60861654501693831620311373055159006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P01LogArgument / pow2z q11EdgeS005G002082P01LogK) = N3.frac (146961753382314377600083477399124706695329) (121723309003387663240622746110318012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (121723309003387663240622746110318012500000 : Nat) := by decide +kernel
  have hInt17 : (1327487381054 : Int) * 121723309003387663240622746110318012500000 ≤ (146961753382314377600083477399124706695329 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (146961753382314377600083477399124706695329 : Int) * 1099511627776 < ((1327487381054 : Int)+1) * 121723309003387663240622746110318012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082P01LogArgument / pow2z q11EdgeS005G002082P01LogK)) = N3.frac (1327487381054) 1099511627776 := root129_rdn_cert (1327487381054 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P01LogDown = N3.frac (663743690527) (549755813888) := by simp only [q11EdgeS005G002082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1327487381054 : Int) * 549755813888 = (663743690527 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082P01LogArgument / pow2z q11EdgeS005G002082P01LogK)) = q11EdgeS005G002082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P01LogUp_exact : rup (q11EdgeS005G002082P01LogArgument / pow2z q11EdgeS005G002082P01LogK) = q11EdgeS005G002082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P01LogArgument = N3.frac (146961753382314377600083477399124706695329) (60861654501693831620311373055159006250000) := by simp only [q11EdgeS005G002082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (121723309003387663240622746110318012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (146961753382314377600083477399124706695329 : Int) * 1 * (121723309003387663240622746110318012500000 : Int) = (146961753382314377600083477399124706695329 : Int) * 60861654501693831620311373055159006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P01LogArgument / pow2z q11EdgeS005G002082P01LogK) = N3.frac (146961753382314377600083477399124706695329) (121723309003387663240622746110318012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (121723309003387663240622746110318012500000 : Nat) := by decide +kernel
  have hInt17 : ((1327487381055 : Int)-1) * 121723309003387663240622746110318012500000 < (146961753382314377600083477399124706695329 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (146961753382314377600083477399124706695329 : Int) * 1099511627776 ≤ (1327487381055 : Int) * 121723309003387663240622746110318012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082P01LogArgument / pow2z q11EdgeS005G002082P01LogK)) = N3.frac (1327487381055) 1099511627776 := root129_rup_cert (1327487381055 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P01LogUp = N3.frac (1327487381055) (1099511627776) := by simp only [q11EdgeS005G002082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1327487381055 : Int) * 1099511627776 = (1327487381055 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082P01LogArgument / pow2z q11EdgeS005G002082P01LogK)) = q11EdgeS005G002082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P01LogY_exact : logCoordinate q11EdgeS005G002082P01LogDown = q11EdgeS005G002082P01LogY := by
  have hBridge1 : q11EdgeS005G002082P01LogDown = N3.frac (663743690527) (549755813888) := by simp only [q11EdgeS005G002082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((663743690527 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (113987876639 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082P01LogDown - (1 : Rat)) = N3.frac (113987876639) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((663743690527 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1213499504415 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P01LogDown + (1 : Rat)) = N3.frac (1213499504415) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (113987876639 : Int) * 549755813888 * (1213499504415 : Int) = (113987876639 : Int) * 549755813888 * (1213499504415 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082P01LogDown - (1 : Rat)) / (q11EdgeS005G002082P01LogDown + (1 : Rat))) = N3.frac (113987876639) (1213499504415) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082P01LogDown = ((q11EdgeS005G002082P01LogDown - (1 : Rat)) / (q11EdgeS005G002082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082P01LogDown = N3.frac (113987876639) (1213499504415) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (113987876639 : Int) * 1213499504415 = (113987876639 : Int) * 1213499504415 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082P01LogDown = q11EdgeS005G002082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082P01LogH0 : Rat := ((25465352852539617215294276130984967437259748532031781049523039380287877491622687592722378969585725650309011587286261045292 : Rat) / 25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625)
def q11EdgeS005G002082P01LogH1 : Rat := ((5777961382720793036098212388996173996831551813822215034220040172534662143919899522207925448419027 : Rat) / 17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625)
def q11EdgeS005G002082P01LogH2 : Rat := ((2356602754241426687863622501686703960836030316731011264845556950321065312 : Rat) / 11708710018635249975937493012969534295262535118435225927127135540924265625)
def q11EdgeS005G002082P01LogH3 : Rat := ((8006108211623921049814998343960417051815499892029 : Rat) / 55658036809199264504841857867843855859318859899375)
def q11EdgeS005G002082P01LogH4 : Rat := ((604271505316887688401532 : Rat) / 5399463839789985549804825)
def q11EdgeS005G002082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P01LogP1 : Rat := ((12993236020667881936321 : Rat) / 1472581047215450604492225)
def q11EdgeS005G002082P01LogP2 : Rat := ((168824182288781335664672793245703888299015041 : Rat) / 2168494940618153162526306150695215163350085450625)
def q11EdgeS005G002082P01LogP3 : Rat := ((2193572446474394314226777930773178792408647164474721680620183204161 : Rat) / 3193284550536886357073861730809872989617055032300516161943764238433890625)
def q11EdgeS005G002082P01LogP4 : Rat := ((28501604525475669624306281062994586497737797241450037883822563626213886377768810744231681 : Rat) / 4702370307486527610548698341688176994613457163745882876120210527230803683862935476489309312890625)
def q11EdgeS005G002082P01LogP5 : Rat := ((370328074567241185014886305222200911950127674241915111170216852660490303743678992702597003001888464187712785601 : Rat) / 6924621391793351292430472768648289308482047264864399661287257236648132632831644256321947837195410064904435418725087890625)
def q11EdgeS005G002082P01LogP6 : Rat := ((4811760077931659508678901693980575867568716299789420915495024541426989853243465359778274287858646636156502524366813027683404607713921 : Rat) / 10197066220697564318587738708074894970570814795624607577483993229371248035466420578230925385709853071019627002524923863584482804345198574462890625)
theorem q11EdgeS005G002082P01LogH6_exact : hsum (q11EdgeS005G002082P01LogY ^ 2) 6 0 = q11EdgeS005G002082P01LogH6 := by
  have hBridge1 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge8 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082P01LogH5_exact : hsum (q11EdgeS005G002082P01LogY ^ 2) 5 1 = q11EdgeS005G002082P01LogH5 := by
  have hBridge1 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge8 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12993236020667881936321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1472581047215450604492225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH6)) = q11EdgeS005G002082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P01LogY ^ 2) 5 0 q11EdgeS005G002082P01LogH6 q11EdgeS005G002082P01LogH5 q11EdgeS005G002082P01LogH6_exact hBridge32
theorem q11EdgeS005G002082P01LogH4_exact : hsum (q11EdgeS005G002082P01LogY ^ 2) 4 2 = q11EdgeS005G002082P01LogH4 := by
  have hBridge1 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge8 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P01LogH4 = N3.frac (604271505316887688401532) (5399463839789985549804825) := by simp only [q11EdgeS005G002082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16198391519369956649414475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12993236020667881936321 : Int) * (1 : Int) * (16198391519369956649414475 : Int) = (12993236020667881936321 : Int) * 1472581047215450604492225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH5) = N3.frac (12993236020667881936321) (16198391519369956649414475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16198391519369956649414475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5399463839789985549804825 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16198391519369956649414475 + (12993236020667881936321 : Int) * 9) * (5399463839789985549804825 : Int) = (604271505316887688401532 : Int) * 9 * 16198391519369956649414475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH5)) = N3.frac (604271505316887688401532) (5399463839789985549804825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5399463839789985549804825 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5399463839789985549804825 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (604271505316887688401532 : Int) * 5399463839789985549804825 = (604271505316887688401532 : Int) * 5399463839789985549804825 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH5)) = q11EdgeS005G002082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P01LogY ^ 2) 4 1 q11EdgeS005G002082P01LogH5 q11EdgeS005G002082P01LogH4 q11EdgeS005G002082P01LogH5_exact hBridge32
theorem q11EdgeS005G002082P01LogH3_exact : hsum (q11EdgeS005G002082P01LogY ^ 2) 3 3 = q11EdgeS005G002082P01LogH3 := by
  have hBridge1 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge8 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P01LogH3 = N3.frac (8006108211623921049814998343960417051815499892029) (55658036809199264504841857867843855859318859899375) := by simp only [q11EdgeS005G002082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P01LogH4 = N3.frac (604271505316887688401532) (5399463839789985549804825) := by simp only [q11EdgeS005G002082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5399463839789985549804825 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7951148115599894929263122552549122265616979985625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12993236020667881936321 : Int) * (604271505316887688401532 : Int) * (7951148115599894929263122552549122265616979985625 : Int) = (7851442289146588650267970201613540885502843772 : Int) * 1472581047215450604492225 * 5399463839789985549804825 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH4) = N3.frac (7851442289146588650267970201613540885502843772) (7951148115599894929263122552549122265616979985625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7951148115599894929263122552549122265616979985625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (55658036809199264504841857867843855859318859899375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7951148115599894929263122552549122265616979985625 + (7851442289146588650267970201613540885502843772 : Int) * 7) * (55658036809199264504841857867843855859318859899375 : Int) = (8006108211623921049814998343960417051815499892029 : Int) * 7 * 7951148115599894929263122552549122265616979985625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH4)) = N3.frac (8006108211623921049814998343960417051815499892029) (55658036809199264504841857867843855859318859899375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55658036809199264504841857867843855859318859899375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55658036809199264504841857867843855859318859899375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8006108211623921049814998343960417051815499892029 : Int) * 55658036809199264504841857867843855859318859899375 = (8006108211623921049814998343960417051815499892029 : Int) * 55658036809199264504841857867843855859318859899375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH4)) = q11EdgeS005G002082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P01LogY ^ 2) 3 2 q11EdgeS005G002082P01LogH4 q11EdgeS005G002082P01LogH3 q11EdgeS005G002082P01LogH4_exact hBridge32
theorem q11EdgeS005G002082P01LogH2_exact : hsum (q11EdgeS005G002082P01LogY ^ 2) 2 4 = q11EdgeS005G002082P01LogH2 := by
  have hBridge1 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge8 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P01LogH2 = N3.frac (2356602754241426687863622501686703960836030316731011264845556950321065312) (11708710018635249975937493012969534295262535118435225927127135540924265625) := by simp only [q11EdgeS005G002082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P01LogH3 = N3.frac (8006108211623921049814998343960417051815499892029) (55658036809199264504841857867843855859318859899375) := by simp only [q11EdgeS005G002082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (55658036809199264504841857867843855859318859899375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11708710018635249975937493012969534295262535118435225927127135540924265625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12993236020667881936321 : Int) * (8006108211623921049814998343960417051815499892029 : Int) * (11708710018635249975937493012969534295262535118435225927127135540924265625 : Int) = (14860750514376692676123899092797101783523293043966079420129842136212187 : Int) * 1472581047215450604492225 * 55658036809199264504841857867843855859318859899375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH3) = N3.frac (14860750514376692676123899092797101783523293043966079420129842136212187) (11708710018635249975937493012969534295262535118435225927127135540924265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11708710018635249975937493012969534295262535118435225927127135540924265625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11708710018635249975937493012969534295262535118435225927127135540924265625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11708710018635249975937493012969534295262535118435225927127135540924265625 + (14860750514376692676123899092797101783523293043966079420129842136212187 : Int) * 5) * (11708710018635249975937493012969534295262535118435225927127135540924265625 : Int) = (2356602754241426687863622501686703960836030316731011264845556950321065312 : Int) * 5 * 11708710018635249975937493012969534295262535118435225927127135540924265625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH3)) = N3.frac (2356602754241426687863622501686703960836030316731011264845556950321065312) (11708710018635249975937493012969534295262535118435225927127135540924265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11708710018635249975937493012969534295262535118435225927127135540924265625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11708710018635249975937493012969534295262535118435225927127135540924265625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2356602754241426687863622501686703960836030316731011264845556950321065312 : Int) * 11708710018635249975937493012969534295262535118435225927127135540924265625 = (2356602754241426687863622501686703960836030316731011264845556950321065312 : Int) * 11708710018635249975937493012969534295262535118435225927127135540924265625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH3)) = q11EdgeS005G002082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P01LogY ^ 2) 2 3 q11EdgeS005G002082P01LogH3 q11EdgeS005G002082P01LogH2 q11EdgeS005G002082P01LogH3_exact hBridge32
theorem q11EdgeS005G002082P01LogH1_exact : hsum (q11EdgeS005G002082P01LogY ^ 2) 1 5 = q11EdgeS005G002082P01LogH1 := by
  have hBridge1 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge8 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P01LogH1 = N3.frac (5777961382720793036098212388996173996831551813822215034220040172534662143919899522207925448419027) (17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625) := by simp only [q11EdgeS005G002082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P01LogH2 = N3.frac (2356602754241426687863622501686703960836030316731011264845556950321065312) (11708710018635249975937493012969534295262535118435225927127135540924265625) := by simp only [q11EdgeS005G002082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11708710018635249975937493012969534295262535118435225927127135540924265625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12993236020667881936321 : Int) * (2356602754241426687863622501686703960836030316731011264845556950321065312 : Int) * (17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 : Int) = (30619895792814845427581082488402114526215280355024852295338417030346530309645050943214065997152 : Int) * 1472581047215450604492225 * 11708710018635249975937493012969534295262535118435225927127135540924265625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH2) = N3.frac (30619895792814845427581082488402114526215280355024852295338417030346530309645050943214065997152) (17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 + (30619895792814845427581082488402114526215280355024852295338417030346530309645050943214065997152 : Int) * 3) * (17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 : Int) = (5777961382720793036098212388996173996831551813822215034220040172534662143919899522207925448419027 : Int) * 3 * 17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH2)) = N3.frac (5777961382720793036098212388996173996831551813822215034220040172534662143919899522207925448419027) (17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5777961382720793036098212388996173996831551813822215034220040172534662143919899522207925448419027 : Int) * 17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 = (5777961382720793036098212388996173996831551813822215034220040172534662143919899522207925448419027 : Int) * 17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH2)) = q11EdgeS005G002082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P01LogY ^ 2) 1 4 q11EdgeS005G002082P01LogH2 q11EdgeS005G002082P01LogH1 q11EdgeS005G002082P01LogH2_exact hBridge32
theorem q11EdgeS005G002082P01LogH0_exact : hsum (q11EdgeS005G002082P01LogY ^ 2) 0 6 = q11EdgeS005G002082P01LogH0 := by
  have hBridge1 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge8 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P01LogH0 = N3.frac (25465352852539617215294276130984967437259748532031781049523039380287877491622687592722378969585725650309011587286261045292) (25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625) := by simp only [q11EdgeS005G002082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P01LogH1 = N3.frac (5777961382720793036098212388996173996831551813822215034220040172534662143919899522207925448419027) (17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625) := by simp only [q11EdgeS005G002082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12993236020667881936321 : Int) * (5777961382720793036098212388996173996831551813822215034220040172534662143919899522207925448419027 : Int) * (25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 : Int) = (75074415963995809715875979274573306158908560862315624803096179244724504573325319541903566535888745659415051960938779667 : Int) * 1472581047215450604492225 * 17242024460783934572011893919523315646916009600401570545774105266512946840830763413794134147265625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH1) = N3.frac (75074415963995809715875979274573306158908560862315624803096179244724504573325319541903566535888745659415051960938779667) (25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 + (75074415963995809715875979274573306158908560862315624803096179244724504573325319541903566535888745659415051960938779667 : Int) * 1) * (25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 : Int) = (25465352852539617215294276130984967437259748532031781049523039380287877491622687592722378969585725650309011587286261045292 : Int) * 1 * 25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH1)) = N3.frac (25465352852539617215294276130984967437259748532031781049523039380287877491622687592722378969585725650309011587286261045292) (25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25465352852539617215294276130984967437259748532031781049523039380287877491622687592722378969585725650309011587286261045292 : Int) * 25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 = (25465352852539617215294276130984967437259748532031781049523039380287877491622687592722378969585725650309011587286261045292 : Int) * 25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P01LogY ^ 2) * q11EdgeS005G002082P01LogH1)) = q11EdgeS005G002082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P01LogY ^ 2) 0 5 q11EdgeS005G002082P01LogH1 q11EdgeS005G002082P01LogH0 q11EdgeS005G002082P01LogH1_exact hBridge32
theorem q11EdgeS005G002082P01LogP0_exact : (q11EdgeS005G002082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P01LogP0 := by
  have hBridge1 : q11EdgeS005G002082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082P01LogP1_exact : (q11EdgeS005G002082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P01LogP1 := by
  have hBridge1 : q11EdgeS005G002082P01LogP1 = N3.frac (12993236020667881936321) (1472581047215450604492225) := by simp only [q11EdgeS005G002082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge10 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (12993236020667881936321 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1 * 1472581047215450604492225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P01LogP0 * (q11EdgeS005G002082P01LogY ^ 2)) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12993236020667881936321 : Int) * 1472581047215450604492225 = (12993236020667881936321 : Int) * 1472581047215450604492225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P01LogP0 * (q11EdgeS005G002082P01LogY ^ 2)) = q11EdgeS005G002082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P01LogY ^ 2) 0 q11EdgeS005G002082P01LogP0 q11EdgeS005G002082P01LogP1 q11EdgeS005G002082P01LogP0_exact hBridge19
theorem q11EdgeS005G002082P01LogP2_exact : (q11EdgeS005G002082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P01LogP2 := by
  have hBridge1 : q11EdgeS005G002082P01LogP2 = N3.frac (168824182288781335664672793245703888299015041) (2168494940618153162526306150695215163350085450625) := by simp only [q11EdgeS005G002082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P01LogP1 = N3.frac (12993236020667881936321) (1472581047215450604492225) := by simp only [q11EdgeS005G002082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge10 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge9.trans hBridge8
  have hInt11 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2168494940618153162526306150695215163350085450625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12993236020667881936321 : Int) * (12993236020667881936321 : Int) * (2168494940618153162526306150695215163350085450625 : Int) = (168824182288781335664672793245703888299015041 : Int) * 1472581047215450604492225 * 1472581047215450604492225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P01LogP1 * (q11EdgeS005G002082P01LogY ^ 2)) = N3.frac (168824182288781335664672793245703888299015041) (2168494940618153162526306150695215163350085450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2168494940618153162526306150695215163350085450625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2168494940618153162526306150695215163350085450625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (168824182288781335664672793245703888299015041 : Int) * 2168494940618153162526306150695215163350085450625 = (168824182288781335664672793245703888299015041 : Int) * 2168494940618153162526306150695215163350085450625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P01LogP1 * (q11EdgeS005G002082P01LogY ^ 2)) = q11EdgeS005G002082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P01LogY ^ 2) 1 q11EdgeS005G002082P01LogP1 q11EdgeS005G002082P01LogP2 q11EdgeS005G002082P01LogP1_exact hBridge19
theorem q11EdgeS005G002082P01LogP3_exact : (q11EdgeS005G002082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P01LogP3 := by
  have hBridge1 : q11EdgeS005G002082P01LogP3 = N3.frac (2193572446474394314226777930773178792408647164474721680620183204161) (3193284550536886357073861730809872989617055032300516161943764238433890625) := by simp only [q11EdgeS005G002082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P01LogP2 = N3.frac (168824182288781335664672793245703888299015041) (2168494940618153162526306150695215163350085450625) := by simp only [q11EdgeS005G002082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge10 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge9.trans hBridge8
  have hInt11 : (2168494940618153162526306150695215163350085450625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3193284550536886357073861730809872989617055032300516161943764238433890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (168824182288781335664672793245703888299015041 : Int) * (12993236020667881936321 : Int) * (3193284550536886357073861730809872989617055032300516161943764238433890625 : Int) = (2193572446474394314226777930773178792408647164474721680620183204161 : Int) * 2168494940618153162526306150695215163350085450625 * 1472581047215450604492225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P01LogP2 * (q11EdgeS005G002082P01LogY ^ 2)) = N3.frac (2193572446474394314226777930773178792408647164474721680620183204161) (3193284550536886357073861730809872989617055032300516161943764238433890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3193284550536886357073861730809872989617055032300516161943764238433890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3193284550536886357073861730809872989617055032300516161943764238433890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2193572446474394314226777930773178792408647164474721680620183204161 : Int) * 3193284550536886357073861730809872989617055032300516161943764238433890625 = (2193572446474394314226777930773178792408647164474721680620183204161 : Int) * 3193284550536886357073861730809872989617055032300516161943764238433890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P01LogP2 * (q11EdgeS005G002082P01LogY ^ 2)) = q11EdgeS005G002082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P01LogY ^ 2) 2 q11EdgeS005G002082P01LogP2 q11EdgeS005G002082P01LogP3 q11EdgeS005G002082P01LogP2_exact hBridge19
theorem q11EdgeS005G002082P01LogP4_exact : (q11EdgeS005G002082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P01LogP4 := by
  have hBridge1 : q11EdgeS005G002082P01LogP4 = N3.frac (28501604525475669624306281062994586497737797241450037883822563626213886377768810744231681) (4702370307486527610548698341688176994613457163745882876120210527230803683862935476489309312890625) := by simp only [q11EdgeS005G002082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P01LogP3 = N3.frac (2193572446474394314226777930773178792408647164474721680620183204161) (3193284550536886357073861730809872989617055032300516161943764238433890625) := by simp only [q11EdgeS005G002082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge10 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge9.trans hBridge8
  have hInt11 : (3193284550536886357073861730809872989617055032300516161943764238433890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4702370307486527610548698341688176994613457163745882876120210527230803683862935476489309312890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2193572446474394314226777930773178792408647164474721680620183204161 : Int) * (12993236020667881936321 : Int) * (4702370307486527610548698341688176994613457163745882876120210527230803683862935476489309312890625 : Int) = (28501604525475669624306281062994586497737797241450037883822563626213886377768810744231681 : Int) * 3193284550536886357073861730809872989617055032300516161943764238433890625 * 1472581047215450604492225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P01LogP3 * (q11EdgeS005G002082P01LogY ^ 2)) = N3.frac (28501604525475669624306281062994586497737797241450037883822563626213886377768810744231681) (4702370307486527610548698341688176994613457163745882876120210527230803683862935476489309312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4702370307486527610548698341688176994613457163745882876120210527230803683862935476489309312890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4702370307486527610548698341688176994613457163745882876120210527230803683862935476489309312890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28501604525475669624306281062994586497737797241450037883822563626213886377768810744231681 : Int) * 4702370307486527610548698341688176994613457163745882876120210527230803683862935476489309312890625 = (28501604525475669624306281062994586497737797241450037883822563626213886377768810744231681 : Int) * 4702370307486527610548698341688176994613457163745882876120210527230803683862935476489309312890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P01LogP3 * (q11EdgeS005G002082P01LogY ^ 2)) = q11EdgeS005G002082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P01LogY ^ 2) 3 q11EdgeS005G002082P01LogP3 q11EdgeS005G002082P01LogP4 q11EdgeS005G002082P01LogP3_exact hBridge19
theorem q11EdgeS005G002082P01LogP5_exact : (q11EdgeS005G002082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P01LogP5 := by
  have hBridge1 : q11EdgeS005G002082P01LogP5 = N3.frac (370328074567241185014886305222200911950127674241915111170216852660490303743678992702597003001888464187712785601) (6924621391793351292430472768648289308482047264864399661287257236648132632831644256321947837195410064904435418725087890625) := by simp only [q11EdgeS005G002082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P01LogP4 = N3.frac (28501604525475669624306281062994586497737797241450037883822563626213886377768810744231681) (4702370307486527610548698341688176994613457163745882876120210527230803683862935476489309312890625) := by simp only [q11EdgeS005G002082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge10 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge9.trans hBridge8
  have hInt11 : (4702370307486527610548698341688176994613457163745882876120210527230803683862935476489309312890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6924621391793351292430472768648289308482047264864399661287257236648132632831644256321947837195410064904435418725087890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28501604525475669624306281062994586497737797241450037883822563626213886377768810744231681 : Int) * (12993236020667881936321 : Int) * (6924621391793351292430472768648289308482047264864399661287257236648132632831644256321947837195410064904435418725087890625 : Int) = (370328074567241185014886305222200911950127674241915111170216852660490303743678992702597003001888464187712785601 : Int) * 4702370307486527610548698341688176994613457163745882876120210527230803683862935476489309312890625 * 1472581047215450604492225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P01LogP4 * (q11EdgeS005G002082P01LogY ^ 2)) = N3.frac (370328074567241185014886305222200911950127674241915111170216852660490303743678992702597003001888464187712785601) (6924621391793351292430472768648289308482047264864399661287257236648132632831644256321947837195410064904435418725087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6924621391793351292430472768648289308482047264864399661287257236648132632831644256321947837195410064904435418725087890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6924621391793351292430472768648289308482047264864399661287257236648132632831644256321947837195410064904435418725087890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (370328074567241185014886305222200911950127674241915111170216852660490303743678992702597003001888464187712785601 : Int) * 6924621391793351292430472768648289308482047264864399661287257236648132632831644256321947837195410064904435418725087890625 = (370328074567241185014886305222200911950127674241915111170216852660490303743678992702597003001888464187712785601 : Int) * 6924621391793351292430472768648289308482047264864399661287257236648132632831644256321947837195410064904435418725087890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P01LogP4 * (q11EdgeS005G002082P01LogY ^ 2)) = q11EdgeS005G002082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P01LogY ^ 2) 4 q11EdgeS005G002082P01LogP4 q11EdgeS005G002082P01LogP5 q11EdgeS005G002082P01LogP4_exact hBridge19
theorem q11EdgeS005G002082P01LogP6_exact : (q11EdgeS005G002082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P01LogP6 := by
  have hBridge1 : q11EdgeS005G002082P01LogP6 = N3.frac (4811760077931659508678901693980575867568716299789420915495024541426989853243465359778274287858646636156502524366813027683404607713921) (10197066220697564318587738708074894970570814795624607577483993229371248035466420578230925385709853071019627002524923863584482804345198574462890625) := by simp only [q11EdgeS005G002082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P01LogP5 = N3.frac (370328074567241185014886305222200911950127674241915111170216852660490303743678992702597003001888464187712785601) (6924621391793351292430472768648289308482047264864399661287257236648132632831644256321947837195410064904435418725087890625) := by simp only [q11EdgeS005G002082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge10 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge9.trans hBridge8
  have hInt11 : (6924621391793351292430472768648289308482047264864399661287257236648132632831644256321947837195410064904435418725087890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10197066220697564318587738708074894970570814795624607577483993229371248035466420578230925385709853071019627002524923863584482804345198574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (370328074567241185014886305222200911950127674241915111170216852660490303743678992702597003001888464187712785601 : Int) * (12993236020667881936321 : Int) * (10197066220697564318587738708074894970570814795624607577483993229371248035466420578230925385709853071019627002524923863584482804345198574462890625 : Int) = (4811760077931659508678901693980575867568716299789420915495024541426989853243465359778274287858646636156502524366813027683404607713921 : Int) * 6924621391793351292430472768648289308482047264864399661287257236648132632831644256321947837195410064904435418725087890625 * 1472581047215450604492225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P01LogP5 * (q11EdgeS005G002082P01LogY ^ 2)) = N3.frac (4811760077931659508678901693980575867568716299789420915495024541426989853243465359778274287858646636156502524366813027683404607713921) (10197066220697564318587738708074894970570814795624607577483993229371248035466420578230925385709853071019627002524923863584482804345198574462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10197066220697564318587738708074894970570814795624607577483993229371248035466420578230925385709853071019627002524923863584482804345198574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10197066220697564318587738708074894970570814795624607577483993229371248035466420578230925385709853071019627002524923863584482804345198574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4811760077931659508678901693980575867568716299789420915495024541426989853243465359778274287858646636156502524366813027683404607713921 : Int) * 10197066220697564318587738708074894970570814795624607577483993229371248035466420578230925385709853071019627002524923863584482804345198574462890625 = (4811760077931659508678901693980575867568716299789420915495024541426989853243465359778274287858646636156502524366813027683404607713921 : Int) * 10197066220697564318587738708074894970570814795624607577483993229371248035466420578230925385709853071019627002524923863584482804345198574462890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P01LogP5 * (q11EdgeS005G002082P01LogY ^ 2)) = q11EdgeS005G002082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P01LogY ^ 2) 5 q11EdgeS005G002082P01LogP5 q11EdgeS005G002082P01LogP6 q11EdgeS005G002082P01LogP5_exact hBridge19
def q11EdgeS005G002082P01LogPositive : QI := ⟨((484647706393 : Rat) / 549755813888), ((242323853197 : Rat) / 274877906944)⟩
theorem q11EdgeS005G002082P01LogPositive_exact : logPos q11EdgeS005G002082P01LogArgument q11EdgeS005G002082P01LogK = q11EdgeS005G002082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082P01LogArgument q11EdgeS005G002082P01LogK q11EdgeS005G002082P01LogDown q11EdgeS005G002082P01LogUp q11EdgeS005G002082P01LogY q11EdgeS005G002082P01LogH0 q11EdgeS005G002082P01LogP6 q11EdgeS005G002082P01LogPositive
    q11EdgeS005G002082P01LogDown_exact q11EdgeS005G002082P01LogUp_exact q11EdgeS005G002082P01LogY_exact q11EdgeS005G002082P01LogH0_exact q11EdgeS005G002082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P01LogDown = N3.frac (663743690527) (549755813888) := by simp only [q11EdgeS005G002082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P01LogUp = N3.frac (1327487381055) (1099511627776) := by simp only [q11EdgeS005G002082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P01LogY = N3.frac (113987876639) (1213499504415) := by simp only [q11EdgeS005G002082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082P01LogH0 = N3.frac (25465352852539617215294276130984967437259748532031781049523039380287877491622687592722378969585725650309011587286261045292) (25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625) := by simp only [q11EdgeS005G002082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P01LogP6 = N3.frac (4811760077931659508678901693980575867568716299789420915495024541426989853243465359778274287858646636156502524366813027683404607713921) (10197066220697564318587738708074894970570814795624607577483993229371248035466420578230925385709853071019627002524923863584482804345198574462890625) := by simp only [q11EdgeS005G002082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (663743690527 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1213499504415 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1213499504415 ≤ (113987876639 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G002082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (113987876639 : Int) * (25465352852539617215294276130984967437259748532031781049523039380287877491622687592722378969585725650309011587286261045292 : Int) * (30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375 : Int) = (2902741499523892644997244651701516673801796187869399998300490162668593587822231669252874408159745628362721665041607904810295687733588 : Int) * 1213499504415 * 25390278436575621405578400151710394131100839971169465424719943201043152987049362273180475403049836904649596535325322265625 := by decide +kernel
  have hBridge21 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogH0) = N3.frac (2902741499523892644997244651701516673801796187869399998300490162668593587822231669252874408159745628362721665041607904810295687733588) (30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2902741499523892644997244651701516673801796187869399998300490162668593587822231669252874408159745628362721665041607904810295687733588 : Int) * (30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375 : Int) = (5805482999047785289994489303403033347603592375738799996600980325337187175644463338505748816319491256725443330083215809620591375467176 : Int) * 1 * 30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogH0)) = N3.frac (5805482999047785289994489303403033347603592375738799996600980325337187175644463338505748816319491256725443330083215809620591375467176) (30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (10197066220697564318587738708074894970570814795624607577483993229371248035466420578230925385709853071019627002524923863584482804345198574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (12374134805303431316203808094944397405490859764153210805655679496437224913088543715057185692985749424664783166302147062145376948556987878695482248245849609375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (113987876639 : Int) * (4811760077931659508678901693980575867568716299789420915495024541426989853243465359778274287858646636156502524366813027683404607713921 : Int) * (12374134805303431316203808094944397405490859764153210805655679496437224913088543715057185692985749424664783166302147062145376948556987878695482248245849609375 : Int) = (548482314179739030347841996155466010854603234435985052992693301046457264416620843463275681916736988231699726845216374985154016371618614750991519 : Int) * 1213499504415 * 10197066220697564318587738708074894970570814795624607577483993229371248035466420578230925385709853071019627002524923863584482804345198574462890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogP6) = N3.frac (548482314179739030347841996155466010854603234435985052992693301046457264416620843463275681916736988231699726845216374985154016371618614750991519) (12374134805303431316203808094944397405490859764153210805655679496437224913088543715057185692985749424664783166302147062145376948556987878695482248245849609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1213499504415 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (113987876639 : Int) * (113987876639 : Int) * (1472581047215450604492225 : Int) = (12993236020667881936321 : Int) * 1213499504415 * 1213499504415 := by decide +kernel
  have hBridge36 : (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) = N3.frac (12993236020667881936321) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G002082P01LogY ^ 2) = (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogY) := pow_two q11EdgeS005G002082P01LogY
  have hBridge38 : (q11EdgeS005G002082P01LogY ^ 2) = N3.frac (12993236020667881936321) (1472581047215450604492225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1472581047215450604492225 - (12993236020667881936321 : Int) * 1) * (1472581047215450604492225 : Int) = (1459587811194782722555904 : Int) * 1 * 1472581047215450604492225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G002082P01LogY ^ 2)) = N3.frac (1459587811194782722555904) (1472581047215450604492225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (12374134805303431316203808094944397405490859764153210805655679496437224913088543715057185692985749424664783166302147062145376948556987878695482248245849609375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1472581047215450604492225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (12264952323034701383190756784545083460460932395194787010904184875499235528729531515678618081213906518156881866041250186742902298430937582704105881600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1459587811194782722555904 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (548482314179739030347841996155466010854603234435985052992693301046457264416620843463275681916736988231699726845216374985154016371618614750991519 : Int) * 1472581047215450604492225 * (12264952323034701383190756784545083460460932395194787010904184875499235528729531515678618081213906518156881866041250186742902298430937582704105881600000000000 : Int) = (548482314179739030347841996155466010854603234435985052992693301046457264416620843463275681916736988231699726845216374985154016371618614750991519 : Int) * 12374134805303431316203808094944397405490859764153210805655679496437224913088543715057185692985749424664783166302147062145376948556987878695482248245849609375 * (1459587811194782722555904 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogP6) / ((1 : Rat) - (q11EdgeS005G002082P01LogY ^ 2))) = N3.frac (548482314179739030347841996155466010854603234435985052992693301046457264416620843463275681916736988231699726845216374985154016371618614750991519) (12264952323034701383190756784545083460460932395194787010904184875499235528729531515678618081213906518156881866041250186742902298430937582704105881600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12264952323034701383190756784545083460460932395194787010904184875499235528729531515678618081213906518156881866041250186742902298430937582704105881600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6132476161517350691595378392272541730230466197597393505452092437749617764364765757839309040606953259078440933020625093371451149215468791352052940800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (548482314179739030347841996155466010854603234435985052992693301046457264416620843463275681916736988231699726845216374985154016371618614750991519 : Int) * (6132476161517350691595378392272541730230466197597393505452092437749617764364765757839309040606953259078440933020625093371451149215468791352052940800000000000 : Int) = (548482314179739030347841996155466010854603234435985052992693301046457264416620843463275681916736988231699726845216374985154016371618614750991519 : Int) * 1 * 12264952323034701383190756784545083460460932395194787010904184875499235528729531515678618081213906518156881866041250186742902298430937582704105881600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogP6) / ((1 : Rat) - (q11EdgeS005G002082P01LogY ^ 2)))) = N3.frac (548482314179739030347841996155466010854603234435985052992693301046457264416620843463275681916736988231699726845216374985154016371618614750991519) (6132476161517350691595378392272541730230466197597393505452092437749617764364765757839309040606953259078440933020625093371451149215468791352052940800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G002082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G002082P01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G002082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1327487381055 : Int) * 549755813888 - (663743690527 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G002082P01LogUp - q11EdgeS005G002082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1327487381054 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (663743690527 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1327487381054 : Int) = (1 : Int) * 1099511627776 * (663743690527 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G002082P01LogUp - q11EdgeS005G002082P01LogDown) / q11EdgeS005G002082P01LogDown) = N3.frac (1) (1327487381054) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (6132476161517350691595378392272541730230466197597393505452092437749617764364765757839309040606953259078440933020625093371451149215468791352052940800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (67457237776690857607549162314997959032535128173571328559973016815245795408012423336232399446676485849862850263226876027085962641370156704872582348800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((5805482999047785289994489303403033347603592375738799996600980325337187175644463338505748816319491256725443330083215809620591375467176 : Int) * 6132476161517350691595378392272541730230466197597393505452092437749617764364765757839309040606953259078440933020625093371451149215468791352052940800000000000 - (548482314179739030347841996155466010854603234435985052992693301046457264416620843463275681916736988231699726845216374985154016371618614750991519 : Int) * 30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375) * (67457237776690857607549162314997959032535128173571328559973016815245795408012423336232399446676485849862850263226876027085962641370156704872582348800000000000 : Int) = (12710418335256986394735421509230615217974119031374865881616269095277887027004892486878100618802540319784741658311698109215351345557453951299334881618904603947 : Int) * 30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375 * 6132476161517350691595378392272541730230466197597393505452092437749617764364765757839309040606953259078440933020625093371451149215468791352052940800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogP6) / ((1 : Rat) - (q11EdgeS005G002082P01LogY ^ 2))))) = N3.frac (12710418335256986394735421509230615217974119031374865881616269095277887027004892486878100618802540319784741658311698109215351345557453951299334881618904603947) (67457237776690857607549162314997959032535128173571328559973016815245795408012423336232399446676485849862850263226876027085962641370156704872582348800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G002082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (67457237776690857607549162314997959032535128173571328559973016815245795408012423336232399446676485849862850263226876027085962641370156704872582348800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (658762087662996656323722288232401943677100861070032505468486492336384720781371321642894525846450057127566897101824961202011353919630436571021312000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((12710418335256986394735421509230615217974119031374865881616269095277887027004892486878100618802540319784741658311698109215351345557453951299334881618904603947 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 67457237776690857607549162314997959032535128173571328559973016815245795408012423336232399446676485849862850263226876027085962641370156704872582348800000000000) * (658762087662996656323722288232401943677100861070032505468486492336384720781371321642894525846450057127566897101824961202011353919630436571021312000000000000000000000 : Int) = (580744262778633671449950913014139905025801362949421436688351349895429209596771523046890373690298331973795743813763093996637724236967562807804419892061096316461216979 : Int) * 67457237776690857607549162314997959032535128173571328559973016815245795408012423336232399446676485849862850263226876027085962641370156704872582348800000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogP6) / ((1 : Rat) - (q11EdgeS005G002082P01LogY ^ 2))))) + ((q11EdgeS005G002082P01LogK : Rat) * L2.lo)) = N3.frac (580744262778633671449950913014139905025801362949421436688351349895429209596771523046890373690298331973795743813763093996637724236967562807804419892061096316461216979) (658762087662996656323722288232401943677100861070032505468486492336384720781371321642894525846450057127566897101824961202011353919630436571021312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (6132476161517350691595378392272541730230466197597393505452092437749617764364765757839309040606953259078440933020625093371451149215468791352052940800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (13491447555338171521509832462999591806507025634714265711994603363049159081602484667246479889335297169972570052645375205417192528274031340974516469760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((5805482999047785289994489303403033347603592375738799996600980325337187175644463338505748816319491256725443330083215809620591375467176 : Int) * 6132476161517350691595378392272541730230466197597393505452092437749617764364765757839309040606953259078440933020625093371451149215468791352052940800000000000 + (548482314179739030347841996155466010854603234435985052992693301046457264416620843463275681916736988231699726845216374985154016371618614750991519 : Int) * 30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375) * (13491447555338171521509832462999591806507025634714265711994603363049159081602484667246479889335297169972570052645375205417192528274031340974516469760000000000 : Int) = (2542083667053810601129475153579653548377907856722733430554772153288745255925582909339053255471746476957381974410559100641189221161425467931902098228685283473 : Int) * 30811090299743377585340054300529124092695193843404369180878128564632814860813428031646304747455074463338863004846979610136102490234375 * 6132476161517350691595378392272541730230466197597393505452092437749617764364765757839309040606953259078440933020625093371451149215468791352052940800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogP6) / ((1 : Rat) - (q11EdgeS005G002082P01LogY ^ 2))))) = N3.frac (2542083667053810601129475153579653548377907856722733430554772153288745255925582909339053255471746476957381974410559100641189221161425467931902098228685283473) (13491447555338171521509832462999591806507025634714265711994603363049159081602484667246479889335297169972570052645375205417192528274031340974516469760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (13491447555338171521509832462999591806507025634714265711994603363049159081602484667246479889335297169972570052645375205417192528274031340974516469760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1327487381054 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (13491447555338171521509832462999591806507025634714265711994603363049159081602484667246479889335297169972570052645375205417192528274031340974516469760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2542083667053810601129475153579653548377907856722733430554772153288745255925582909339053255471746476957381974410559100641189221161425467931902098228685283473 : Int) * 1327487381054 + (1 : Int) * 13491447555338171521509832462999591806507025634714265711994603363049159081602484667246479889335297169972570052645375205417192528274031340974516469760000000000) * (13491447555338171521509832462999591806507025634714265711994603363049159081602484667246479889335297169972570052645375205417192528274031340974516469760000000000 : Int) = (2542083667063973746744182403032833579015447958621509868062904170768582583598935717946460600010900693809572880065544201510691331900106816307284687668685283473 : Int) * 13491447555338171521509832462999591806507025634714265711994603363049159081602484667246479889335297169972570052645375205417192528274031340974516469760000000000 * 1327487381054 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogP6) / ((1 : Rat) - (q11EdgeS005G002082P01LogY ^ 2))))) + ((q11EdgeS005G002082P01LogUp - q11EdgeS005G002082P01LogDown) / q11EdgeS005G002082P01LogDown)) = N3.frac (2542083667063973746744182403032833579015447958621509868062904170768582583598935717946460600010900693809572880065544201510691331900106816307284687668685283473) (13491447555338171521509832462999591806507025634714265711994603363049159081602484667246479889335297169972570052645375205417192528274031340974516469760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G002082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (13491447555338171521509832462999591806507025634714265711994603363049159081602484667246479889335297169972570052645375205417192528274031340974516469760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (658762087662996656323722288232401943677100861070032505468486492336384720781371321642894525846450057127566897101824961202011353919630436571021312000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2542083667063973746744182403032833579015447958621509868062904170768582583598935717946460600010900693809572880065544201510691331900106816307284687668685283473 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 13491447555338171521509832462999591806507025634714265711994603363049159081602484667246479889335297169972570052645375205417192528274031340974516469760000000000) * (658762087662996656323722288232401943677100861070032505468486492336384720781371321642894525846450057127566897101824961202011353919630436571021312000000000000000000000 : Int) = (580744262779247756792264855823810252044460248926449575533378565586235823068937139449912328540493405924961321367109767670348350840544779665852999182743635087192394541 : Int) * 13491447555338171521509832462999591806507025634714265711994603363049159081602484667246479889335297169972570052645375205417192528274031340974516469760000000000 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogP6) / ((1 : Rat) - (q11EdgeS005G002082P01LogY ^ 2))))) + ((q11EdgeS005G002082P01LogUp - q11EdgeS005G002082P01LogDown) / q11EdgeS005G002082P01LogDown)) + ((q11EdgeS005G002082P01LogK : Rat) * L2.hi)) = N3.frac (580744262779247756792264855823810252044460248926449575533378565586235823068937139449912328540493405924961321367109767670348350840544779665852999182743635087192394541) (658762087662996656323722288232401943677100861070032505468486492336384720781371321642894525846450057127566897101824961202011353919630436571021312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (658762087662996656323722288232401943677100861070032505468486492336384720781371321642894525846450057127566897101824961202011353919630436571021312000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (969295412786 : Int) * 658762087662996656323722288232401943677100861070032505468486492336384720781371321642894525846450057127566897101824961202011353919630436571021312000000000000000000000 ≤ (580744262778633671449950913014139905025801362949421436688351349895429209596771523046890373690298331973795743813763093996637724236967562807804419892061096316461216979 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (580744262778633671449950913014139905025801362949421436688351349895429209596771523046890373690298331973795743813763093996637724236967562807804419892061096316461216979 : Int) * 1099511627776 < ((969295412786 : Int)+1) * 658762087662996656323722288232401943677100861070032505468486492336384720781371321642894525846450057127566897101824961202011353919630436571021312000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogP6) / ((1 : Rat) - (q11EdgeS005G002082P01LogY ^ 2))))) + ((q11EdgeS005G002082P01LogK : Rat) * L2.lo))) = N3.frac (969295412786) 1099511627776 := root129_rdn_cert (969295412786 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (658762087662996656323722288232401943677100861070032505468486492336384720781371321642894525846450057127566897101824961202011353919630436571021312000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((969295412788 : Int)-1) * 658762087662996656323722288232401943677100861070032505468486492336384720781371321642894525846450057127566897101824961202011353919630436571021312000000000000000000000 < (580744262779247756792264855823810252044460248926449575533378565586235823068937139449912328540493405924961321367109767670348350840544779665852999182743635087192394541 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (580744262779247756792264855823810252044460248926449575533378565586235823068937139449912328540493405924961321367109767670348350840544779665852999182743635087192394541 : Int) * 1099511627776 ≤ (969295412788 : Int) * 658762087662996656323722288232401943677100861070032505468486492336384720781371321642894525846450057127566897101824961202011353919630436571021312000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogP6) / ((1 : Rat) - (q11EdgeS005G002082P01LogY ^ 2))))) + ((q11EdgeS005G002082P01LogUp - q11EdgeS005G002082P01LogDown) / q11EdgeS005G002082P01LogDown)) + ((q11EdgeS005G002082P01LogK : Rat) * L2.hi))) = N3.frac (969295412788) 1099511627776 := root129_rup_cert (969295412788 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G002082P01LogPositive.lo = N3.frac (484647706393) (549755813888) := by simp only [q11EdgeS005G002082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G002082P01LogPositive.hi = N3.frac (242323853197) (274877906944) := by simp only [q11EdgeS005G002082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (969295412786 : Int) * 549755813888 = (484647706393 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogP6) / ((1 : Rat) - (q11EdgeS005G002082P01LogY ^ 2))))) + ((q11EdgeS005G002082P01LogK : Rat) * L2.lo))) = q11EdgeS005G002082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (969295412788 : Int) * 274877906944 = (242323853197 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P01LogY * q11EdgeS005G002082P01LogP6) / ((1 : Rat) - (q11EdgeS005G002082P01LogY ^ 2))))) + ((q11EdgeS005G002082P01LogUp - q11EdgeS005G002082P01LogDown) / q11EdgeS005G002082P01LogDown)) + ((q11EdgeS005G002082P01LogK : Rat) * L2.hi))) = q11EdgeS005G002082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G002082P01LogValue : QI := ⟨((484647706393 : Rat) / 549755813888), ((242323853197 : Rat) / 274877906944)⟩
theorem q11EdgeS005G002082P01LogValue_exact : logI q11EdgeS005G002082P01LogArgument = q11EdgeS005G002082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082P01LogArgument q11EdgeS005G002082P01LogK q11EdgeS005G002082P01LogPositive q11EdgeS005G002082P01LogValue q11EdgeS005G002082P01LogK_exact q11EdgeS005G002082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P01LogArgument = N3.frac (146961753382314377600083477399124706695329) (60861654501693831620311373055159006250000) := by simp only [q11EdgeS005G002082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (60861654501693831620311373055159006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 60861654501693831620311373055159006250000 < (146961753382314377600083477399124706695329 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P01LogPositive.lo = N3.frac (484647706393) (549755813888) := by simp only [q11EdgeS005G002082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082P01LogPositive.hi = N3.frac (242323853197) (274877906944) := by simp only [q11EdgeS005G002082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082P01LogValue.lo = N3.frac (484647706393) (549755813888) := by simp only [q11EdgeS005G002082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082P01LogValue.hi = N3.frac (242323853197) (274877906944) := by simp only [q11EdgeS005G002082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (484647706393 : Int) * 549755813888 = (484647706393 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P01LogPositive.lo = q11EdgeS005G002082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (242323853197 : Int) * 274877906944 = (242323853197 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082P01LogPositive.hi = q11EdgeS005G002082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082P01AtanMagnitude : Rat := ((269901096228154234927 : Rat) / 272240980818750000000)
def q11EdgeS005G002082P01AtanReduced : Rat := ((269901096228154234927 : Rat) / 272240980818750000000)
def q11EdgeS005G002082P01AtanRatio : Rat := ((262881442456366939708 : Rat) / 1898667211959462704781)
def q11EdgeS005G002082P01AtanDown : Rat := ((76116867897 : Rat) / 549755813888)
def q11EdgeS005G002082P01AtanUp : Rat := ((152233735795 : Rat) / 1099511627776)
def q11EdgeS005G002082P01AtanIndex : Nat := 3
theorem q11EdgeS005G002082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082P01AtanArgument = q11EdgeS005G002082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082P01AtanArgument = N3.frac (269901096228154234927) (272240980818750000000) := by simp only [q11EdgeS005G002082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (272240980818750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 272240980818750000000 ≤ (269901096228154234927 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P01AtanMagnitude = N3.frac (269901096228154234927) (272240980818750000000) := by simp only [q11EdgeS005G002082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (269901096228154234927 : Int) * 272240980818750000000 = (269901096228154234927 : Int) * 272240980818750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P01AtanArgument = q11EdgeS005G002082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082P01AtanMagnitude = q11EdgeS005G002082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G002082P01AtanMagnitude = N3.frac (269901096228154234927) (272240980818750000000) := by simp only [q11EdgeS005G002082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (272240980818750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (269901096228154234927 : Int) * 1 ≤ (1 : Int) * 272240980818750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G002082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P01AtanReduced = N3.frac (269901096228154234927) (272240980818750000000) := by simp only [q11EdgeS005G002082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (269901096228154234927 : Int) * 272240980818750000000 = (269901096228154234927 : Int) * 272240980818750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P01AtanMagnitude = q11EdgeS005G002082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P01AtanIndex_exact : atIdx q11EdgeS005G002082P01AtanReduced = q11EdgeS005G002082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G002082P01AtanReduced = N3.frac (269901096228154234927) (272240980818750000000) := by simp only [q11EdgeS005G002082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (272240980818750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 272240980818750000000 ≤ (269901096228154234927 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (272240980818750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 272240980818750000000 ≤ (269901096228154234927 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (272240980818750000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 272240980818750000000 ≤ (269901096228154234927 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G002082P01AtanIndex]
theorem q11EdgeS005G002082P01AtanRatio_exact : (q11EdgeS005G002082P01AtanReduced - (q11EdgeS005G002082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082P01AtanReduced * ((q11EdgeS005G002082P01AtanIndex : Rat) / 4)) = q11EdgeS005G002082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G002082P01AtanReduced = N3.frac (269901096228154234927) (272240980818750000000) := by simp only [q11EdgeS005G002082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G002082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G002082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G002082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((269901096228154234927 : Int) * 4 - (3 : Int) * 272240980818750000000) * (272240980818750000000 : Int) = (65720360614091734927 : Int) * 272240980818750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082P01AtanReduced - ((q11EdgeS005G002082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (65720360614091734927) (272240980818750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (362987974425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (269901096228154234927 : Int) * (3 : Int) * (362987974425000000000 : Int) = (269901096228154234927 : Int) * 272240980818750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P01AtanReduced * ((q11EdgeS005G002082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (269901096228154234927) (362987974425000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (362987974425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (362987974425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 362987974425000000000 + (269901096228154234927 : Int) * 1) * (362987974425000000000 : Int) = (632889070653154234927 : Int) * 1 * 362987974425000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082P01AtanReduced * ((q11EdgeS005G002082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (632889070653154234927) (362987974425000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (362987974425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1898667211959462704781 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (632889070653154234927 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (65720360614091734927 : Int) * 362987974425000000000 * (1898667211959462704781 : Int) = (262881442456366939708 : Int) * 272240980818750000000 * (632889070653154234927 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082P01AtanReduced - ((q11EdgeS005G002082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P01AtanReduced * ((q11EdgeS005G002082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (262881442456366939708) (1898667211959462704781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082P01AtanRatio = N3.frac (262881442456366939708) (1898667211959462704781) := by simp only [q11EdgeS005G002082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1898667211959462704781 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1898667211959462704781 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (262881442456366939708 : Int) * 1898667211959462704781 = (262881442456366939708 : Int) * 1898667211959462704781 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082P01AtanReduced - ((q11EdgeS005G002082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P01AtanReduced * ((q11EdgeS005G002082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082P01AtanDown_exact : rdn q11EdgeS005G002082P01AtanRatio = q11EdgeS005G002082P01AtanDown := by
  have hBridge1 : q11EdgeS005G002082P01AtanRatio = N3.frac (262881442456366939708) (1898667211959462704781) := by simp only [q11EdgeS005G002082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1898667211959462704781 : Nat) := by decide +kernel
  have hInt3 : (152233735794 : Int) * 1898667211959462704781 ≤ (262881442456366939708 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (262881442456366939708 : Int) * 1099511627776 < ((152233735794 : Int)+1) * 1898667211959462704781 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082P01AtanRatio) = N3.frac (152233735794) 1099511627776 := root129_rdn_cert (152233735794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (152233735794 : Int) * 549755813888 = (76116867897 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082P01AtanRatio) = q11EdgeS005G002082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082P01AtanUp_exact : rup q11EdgeS005G002082P01AtanRatio = q11EdgeS005G002082P01AtanUp := by
  have hBridge1 : q11EdgeS005G002082P01AtanRatio = N3.frac (262881442456366939708) (1898667211959462704781) := by simp only [q11EdgeS005G002082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1898667211959462704781 : Nat) := by decide +kernel
  have hInt3 : ((152233735795 : Int)-1) * 1898667211959462704781 < (262881442456366939708 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (262881442456366939708 : Int) * 1099511627776 ≤ (152233735795 : Int) * 1898667211959462704781 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082P01AtanRatio) = N3.frac (152233735795) 1099511627776 := root129_rup_cert (152233735795 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P01AtanUp = N3.frac (152233735795) (1099511627776) := by simp only [q11EdgeS005G002082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (152233735795 : Int) * 1099511627776 = (152233735795 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082P01AtanRatio) = q11EdgeS005G002082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082P01AtanH0 : Rat := ((137818856524128161384873677237899077120340444308130778015652050994476182865286769648335589257440320900637472802910071499 : Rat) / (55 * 2 ^ 390))
def q11EdgeS005G002082P01AtanH1 : Rat := ((453696370968514287782059001153985731634515168195269285072814991406419224514244796842361599273807 : Rat) / (165 * 2 ^ 312))
def q11EdgeS005G002082P01AtanH2 : Rat := ((299579661663641107892339719608640910002798363460919678678271700744265899 : Rat) / (55 * 2 ^ 234))
def q11EdgeS005G002082P01AtanH3 : Rat := ((990036043933943773809376142043126675111685854375 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G002082P01AtanH4 : Rat := ((3272402005734186087618503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G002082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P01AtanP1 : Rat := ((5793777578449349202609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G002082P01AtanP2 : Rat := ((33567858628542404753738321307889344132406881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G002082P01AtanP3 : Rat := ((194484706678606505992436867577044562231011161077419242893294752529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G002082P01AtanP4 : Rat := ((1126801132905808774569580451255417058791376821229462274862824577857273481883710136148161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G002082P01AtanP5 : Rat := ((6528435139201000054627034823307833719223482854947814169001810081164243792469441867161828644678724972031752049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G002082P01AtanP6 : Rat := ((37824301131863610075759434803828142332936812825540306908011972996812231145583948058645279081026173560034922382721040931847351895841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G002082P01AtanH6_exact : hsum (-q11EdgeS005G002082P01AtanDown ^ 2) 6 0 = q11EdgeS005G002082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge8 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (-5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082P01AtanH5_exact : hsum (-q11EdgeS005G002082P01AtanDown ^ 2) 5 1 = q11EdgeS005G002082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge8 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (-5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5793777578449349202609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH6)) = q11EdgeS005G002082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P01AtanDown ^ 2) 5 0 q11EdgeS005G002082P01AtanH6 q11EdgeS005G002082P01AtanH5 q11EdgeS005G002082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8665951725dcec64 : q11EdgeS005G002082P01AtanH4 = N3.frac (3272402005734186087618503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanH4_exact : hsum (-q11EdgeS005G002082P01AtanDown ^ 2) 4 2 = q11EdgeS005G002082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge8 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (-5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P01AtanH4 = N3.frac (3272402005734186087618503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8665951725dcec64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5793777578449349202609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-5793777578449349202609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH5) = N3.frac (-5793777578449349202609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-5793777578449349202609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3272402005734186087618503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH5)) = N3.frac (3272402005734186087618503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3272402005734186087618503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3272402005734186087618503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH5)) = q11EdgeS005G002082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P01AtanDown ^ 2) 4 1 q11EdgeS005G002082P01AtanH5 q11EdgeS005G002082P01AtanH4 q11EdgeS005G002082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_70947a105fa6e6af : q11EdgeS005G002082P01AtanH3 = N3.frac (990036043933943773809376142043126675111685854375) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanH3_exact : hsum (-q11EdgeS005G002082P01AtanDown ^ 2) 3 3 = q11EdgeS005G002082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge8 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (-5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P01AtanH3 = N3.frac (990036043933943773809376142043126675111685854375) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_70947a105fa6e6af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P01AtanH4 = N3.frac (3272402005734186087618503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8665951725dcec64
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5793777578449349202609 : Int) * (3272402005734186087618503 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-2106618818721711779379597207045414414538252703 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH4) = N3.frac (-2106618818721711779379597207045414414538252703) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-2106618818721711779379597207045414414538252703 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (990036043933943773809376142043126675111685854375 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH4)) = N3.frac (990036043933943773809376142043126675111685854375) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (990036043933943773809376142043126675111685854375 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (990036043933943773809376142043126675111685854375 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH4)) = q11EdgeS005G002082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P01AtanDown ^ 2) 3 2 q11EdgeS005G002082P01AtanH4 q11EdgeS005G002082P01AtanH3 q11EdgeS005G002082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_652cbf838803b22b : q11EdgeS005G002082P01AtanH2 = N3.frac (299579661663641107892339719608640910002798363460919678678271700744265899) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanH2_exact : hsum (-q11EdgeS005G002082P01AtanDown ^ 2) 2 4 = q11EdgeS005G002082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge8 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (-5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P01AtanH2 = N3.frac (299579661663641107892339719608640910002798363460919678678271700744265899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_652cbf838803b22b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P01AtanH3 = N3.frac (990036043933943773809376142043126675111685854375) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_70947a105fa6e6af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5793777578449349202609 : Int) * (990036043933943773809376142043126675111685854375 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-819435519028739750957907666309641981010086262915465949775873020580625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH3) = N3.frac (-819435519028739750957907666309641981010086262915465949775873020580625) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-819435519028739750957907666309641981010086262915465949775873020580625 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (299579661663641107892339719608640910002798363460919678678271700744265899 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH3)) = N3.frac (299579661663641107892339719608640910002798363460919678678271700744265899) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (299579661663641107892339719608640910002798363460919678678271700744265899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (299579661663641107892339719608640910002798363460919678678271700744265899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH3)) = q11EdgeS005G002082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P01AtanDown ^ 2) 2 3 q11EdgeS005G002082P01AtanH3 q11EdgeS005G002082P01AtanH2 q11EdgeS005G002082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7606a31ee79f461e : q11EdgeS005G002082P01AtanH1 = N3.frac (453696370968514287782059001153985731634515168195269285072814991406419224514244796842361599273807) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanH1_exact : hsum (-q11EdgeS005G002082P01AtanDown ^ 2) 1 5 = q11EdgeS005G002082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge8 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (-5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P01AtanH1 = N3.frac (453696370968514287782059001153985731634515168195269285072814991406419224514244796842361599273807) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7606a31ee79f461e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P01AtanH2 = N3.frac (299579661663641107892339719608640910002798363460919678678271700744265899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_652cbf838803b22b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-5793777578449349202609 : Int) * (299579661663641107892339719608640910002798363460919678678271700744265899 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-1735697926706245910832147843626326829053210509930944490164909674711931565479898775544720530491 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH2) = N3.frac (-1735697926706245910832147843626326829053210509930944490164909674711931565479898775544720530491) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-1735697926706245910832147843626326829053210509930944490164909674711931565479898775544720530491 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (453696370968514287782059001153985731634515168195269285072814991406419224514244796842361599273807 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH2)) = N3.frac (453696370968514287782059001153985731634515168195269285072814991406419224514244796842361599273807) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (453696370968514287782059001153985731634515168195269285072814991406419224514244796842361599273807 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (453696370968514287782059001153985731634515168195269285072814991406419224514244796842361599273807 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH2)) = q11EdgeS005G002082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P01AtanDown ^ 2) 1 4 q11EdgeS005G002082P01AtanH2 q11EdgeS005G002082P01AtanH1 q11EdgeS005G002082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32f9c556e9ddd510 : q11EdgeS005G002082P01AtanH0 = N3.frac (137818856524128161384873677237899077120340444308130778015652050994476182865286769648335589257440320900637472802910071499) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanH0_exact : hsum (-q11EdgeS005G002082P01AtanDown ^ 2) 0 6 = q11EdgeS005G002082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge8 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (-5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P01AtanH0 = N3.frac (137818856524128161384873677237899077120340444308130778015652050994476182865286769648335589257440320900637472802910071499) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_32f9c556e9ddd510
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P01AtanH1 = N3.frac (453696370968514287782059001153985731634515168195269285072814991406419224514244796842361599273807) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7606a31ee79f461e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-5793777578449349202609 : Int) * (453696370968514287782059001153985731634515168195269285072814991406419224514244796842361599273807 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-876205287180405442348543914606443473540237923907594255525941788468757770383411703842627959754582155001857722969920821 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH1) = N3.frac (-876205287180405442348543914606443473540237923907594255525941788468757770383411703842627959754582155001857722969920821) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-876205287180405442348543914606443473540237923907594255525941788468757770383411703842627959754582155001857722969920821 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (137818856524128161384873677237899077120340444308130778015652050994476182865286769648335589257440320900637472802910071499 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH1)) = N3.frac (137818856524128161384873677237899077120340444308130778015652050994476182865286769648335589257440320900637472802910071499) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (137818856524128161384873677237899077120340444308130778015652050994476182865286769648335589257440320900637472802910071499 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (137818856524128161384873677237899077120340444308130778015652050994476182865286769648335589257440320900637472802910071499 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P01AtanDown ^ 2)) * q11EdgeS005G002082P01AtanH1)) = q11EdgeS005G002082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P01AtanDown ^ 2) 0 5 q11EdgeS005G002082P01AtanH1 q11EdgeS005G002082P01AtanH0 q11EdgeS005G002082P01AtanH1_exact hBridge33
theorem q11EdgeS005G002082P01AtanP0_exact : (q11EdgeS005G002082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G002082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_717d3dfde522446e : q11EdgeS005G002082P01AtanP1 = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanP1_exact : (q11EdgeS005G002082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G002082P01AtanP1 = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_717d3dfde522446e
  have hBridge2 : q11EdgeS005G002082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge10 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5793777578449349202609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P01AtanP0 * (q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5793777578449349202609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (5793777578449349202609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P01AtanP0 * (q11EdgeS005G002082P01AtanDown ^ 2)) = q11EdgeS005G002082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P01AtanDown ^ 2) 0 q11EdgeS005G002082P01AtanP0 q11EdgeS005G002082P01AtanP1 q11EdgeS005G002082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b2067ca3b989d4b : q11EdgeS005G002082P01AtanP2 = N3.frac (33567858628542404753738321307889344132406881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanP2_exact : (q11EdgeS005G002082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G002082P01AtanP2 = N3.frac (33567858628542404753738321307889344132406881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b2067ca3b989d4b
  have hBridge2 : q11EdgeS005G002082P01AtanP1 = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_717d3dfde522446e
  have hBridge3 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge10 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5793777578449349202609 : Int) * (5793777578449349202609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (33567858628542404753738321307889344132406881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P01AtanP1 * (q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (33567858628542404753738321307889344132406881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33567858628542404753738321307889344132406881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (33567858628542404753738321307889344132406881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P01AtanP1 * (q11EdgeS005G002082P01AtanDown ^ 2)) = q11EdgeS005G002082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P01AtanDown ^ 2) 1 q11EdgeS005G002082P01AtanP1 q11EdgeS005G002082P01AtanP2 q11EdgeS005G002082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_31758d666044c7e7 : q11EdgeS005G002082P01AtanP3 = N3.frac (194484706678606505992436867577044562231011161077419242893294752529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanP3_exact : (q11EdgeS005G002082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G002082P01AtanP3 = N3.frac (194484706678606505992436867577044562231011161077419242893294752529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_31758d666044c7e7
  have hBridge2 : q11EdgeS005G002082P01AtanP2 = N3.frac (33567858628542404753738321307889344132406881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b2067ca3b989d4b
  have hBridge3 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge10 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33567858628542404753738321307889344132406881 : Int) * (5793777578449349202609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (194484706678606505992436867577044562231011161077419242893294752529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P01AtanP2 * (q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (194484706678606505992436867577044562231011161077419242893294752529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194484706678606505992436867577044562231011161077419242893294752529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (194484706678606505992436867577044562231011161077419242893294752529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P01AtanP2 * (q11EdgeS005G002082P01AtanDown ^ 2)) = q11EdgeS005G002082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P01AtanDown ^ 2) 2 q11EdgeS005G002082P01AtanP2 q11EdgeS005G002082P01AtanP3 q11EdgeS005G002082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2a9aee6d317c2a7e : q11EdgeS005G002082P01AtanP4 = N3.frac (1126801132905808774569580451255417058791376821229462274862824577857273481883710136148161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanP4_exact : (q11EdgeS005G002082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G002082P01AtanP4 = N3.frac (1126801132905808774569580451255417058791376821229462274862824577857273481883710136148161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2a9aee6d317c2a7e
  have hBridge2 : q11EdgeS005G002082P01AtanP3 = N3.frac (194484706678606505992436867577044562231011161077419242893294752529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_31758d666044c7e7
  have hBridge3 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge10 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194484706678606505992436867577044562231011161077419242893294752529 : Int) * (5793777578449349202609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1126801132905808774569580451255417058791376821229462274862824577857273481883710136148161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P01AtanP3 * (q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (1126801132905808774569580451255417058791376821229462274862824577857273481883710136148161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1126801132905808774569580451255417058791376821229462274862824577857273481883710136148161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1126801132905808774569580451255417058791376821229462274862824577857273481883710136148161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P01AtanP3 * (q11EdgeS005G002082P01AtanDown ^ 2)) = q11EdgeS005G002082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P01AtanDown ^ 2) 3 q11EdgeS005G002082P01AtanP3 q11EdgeS005G002082P01AtanP4 q11EdgeS005G002082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f539847f262deacf : q11EdgeS005G002082P01AtanP5 = N3.frac (6528435139201000054627034823307833719223482854947814169001810081164243792469441867161828644678724972031752049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanP5_exact : (q11EdgeS005G002082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G002082P01AtanP5 = N3.frac (6528435139201000054627034823307833719223482854947814169001810081164243792469441867161828644678724972031752049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f539847f262deacf
  have hBridge2 : q11EdgeS005G002082P01AtanP4 = N3.frac (1126801132905808774569580451255417058791376821229462274862824577857273481883710136148161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2a9aee6d317c2a7e
  have hBridge3 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge10 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1126801132905808774569580451255417058791376821229462274862824577857273481883710136148161 : Int) * (5793777578449349202609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6528435139201000054627034823307833719223482854947814169001810081164243792469441867161828644678724972031752049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P01AtanP4 * (q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (6528435139201000054627034823307833719223482854947814169001810081164243792469441867161828644678724972031752049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6528435139201000054627034823307833719223482854947814169001810081164243792469441867161828644678724972031752049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6528435139201000054627034823307833719223482854947814169001810081164243792469441867161828644678724972031752049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P01AtanP4 * (q11EdgeS005G002082P01AtanDown ^ 2)) = q11EdgeS005G002082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P01AtanDown ^ 2) 4 q11EdgeS005G002082P01AtanP4 q11EdgeS005G002082P01AtanP5 q11EdgeS005G002082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c45c5637e1238212 : q11EdgeS005G002082P01AtanP6 = N3.frac (37824301131863610075759434803828142332936812825540306908011972996812231145583948058645279081026173560034922382721040931847351895841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanP6_exact : (q11EdgeS005G002082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G002082P01AtanP6 = N3.frac (37824301131863610075759434803828142332936812825540306908011972996812231145583948058645279081026173560034922382721040931847351895841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c45c5637e1238212
  have hBridge2 : q11EdgeS005G002082P01AtanP5 = N3.frac (6528435139201000054627034823307833719223482854947814169001810081164243792469441867161828644678724972031752049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f539847f262deacf
  have hBridge3 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76116867897 : Int) * (76116867897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5793777578449349202609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P01AtanDown ^ 2) = (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanDown) := pow_two q11EdgeS005G002082P01AtanDown
  have hBridge10 : (q11EdgeS005G002082P01AtanDown ^ 2) = N3.frac (5793777578449349202609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6528435139201000054627034823307833719223482854947814169001810081164243792469441867161828644678724972031752049 : Int) * (5793777578449349202609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (37824301131863610075759434803828142332936812825540306908011972996812231145583948058645279081026173560034922382721040931847351895841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P01AtanP5 * (q11EdgeS005G002082P01AtanDown ^ 2)) = N3.frac (37824301131863610075759434803828142332936812825540306908011972996812231145583948058645279081026173560034922382721040931847351895841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37824301131863610075759434803828142332936812825540306908011972996812231145583948058645279081026173560034922382721040931847351895841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (37824301131863610075759434803828142332936812825540306908011972996812231145583948058645279081026173560034922382721040931847351895841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P01AtanP5 * (q11EdgeS005G002082P01AtanDown ^ 2)) = q11EdgeS005G002082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P01AtanDown ^ 2) 5 q11EdgeS005G002082P01AtanP5 q11EdgeS005G002082P01AtanP6 q11EdgeS005G002082P01AtanP5_exact hBridge19
def q11EdgeS005G002082P01AtanSeries : QI := ⟨((41216638172732849269114688179762805491676573497508494843314025698427636449660264498333926170888002458562509826481610913581888130008858712439774369315251681 : Rat) / (715 * 2 ^ 507)), ((41216638173322013742769932307158307962998994364426321342466014368769930958891293749285146806165161881709339811475569434573685832846089872817868709740976671 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS005G002082P01AtanShifted : QI := ⟨((22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729 : Rat) / (68187713623046875 * 2 ^ 507)), ((22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS005G002082P01AtanPositive : QI := ⟨((22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729 : Rat) / (68187713623046875 * 2 ^ 507)), ((22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS005G002082P01AtanValue : QI := ⟨((858808951613 : Rat) / 1099511627776), ((13418889869 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_c8a116922a2d3de0 : q11EdgeS005G002082P01AtanSeries.lo = N3.frac (41216638172732849269114688179762805491676573497508494843314025698427636449660264498333926170888002458562509826481610913581888130008858712439774369315251681) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8219ab5eaefa3399 : q11EdgeS005G002082P01AtanSeries.hi = N3.frac (41216638173322013742769932307158307962998994364426321342466014368769930958891293749285146806165161881709339811475569434573685832846089872817868709740976671) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanSeries_exact : atser q11EdgeS005G002082P01AtanRatio = q11EdgeS005G002082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082P01AtanRatio q11EdgeS005G002082P01AtanDown q11EdgeS005G002082P01AtanUp q11EdgeS005G002082P01AtanH0 q11EdgeS005G002082P01AtanP6 q11EdgeS005G002082P01AtanSeries
    q11EdgeS005G002082P01AtanDown_exact q11EdgeS005G002082P01AtanUp_exact q11EdgeS005G002082P01AtanH0_exact q11EdgeS005G002082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P01AtanDown = N3.frac (76116867897) (549755813888) := by simp only [q11EdgeS005G002082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P01AtanUp = N3.frac (152233735795) (1099511627776) := by simp only [q11EdgeS005G002082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P01AtanH0 = N3.frac (137818856524128161384873677237899077120340444308130778015652050994476182865286769648335589257440320900637472802910071499) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_32f9c556e9ddd510
  have hBridge7 : q11EdgeS005G002082P01AtanP6 = N3.frac (37824301131863610075759434803828142332936812825540306908011972996812231145583948058645279081026173560034922382721040931847351895841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c45c5637e1238212
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (76116867897 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G002082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (76116867897 : Int) * (137818856524128161384873677237899077120340444308130778015652050994476182865286769648335589257440320900637472802910071499 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (10490339695762659853229926264349779894987168771068275993217218963863651087869847992344229193432237230355110580427036229460207767603 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanH0) = N3.frac (10490339695762659853229926264349779894987168771068275993217218963863651087869847992344229193432237230355110580427036229460207767603) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (76116867897 : Int) * (37824301131863610075759434803828142332936812825540306908011972996812231145583948058645279081026173560034922382721040931847351895841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2879067332550409985558099060914370819847064773889866848565983879492687800222242349303612316593166812068572385712225948011754664425001900716377 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanP6) = N3.frac (2879067332550409985558099060914370819847064773889866848565983879492687800222242349303612316593166812068572385712225948011754664425001900716377) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2879067332550409985558099060914370819847064773889866848565983879492687800222242349303612316593166812068572385712225948011754664425001900716377 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2879067332550409985558099060914370819847064773889866848565983879492687800222242349303612316593166812068572385712225948011754664425001900716377 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanP6) / (13 : Rat)) = N3.frac (2879067332550409985558099060914370819847064773889866848565983879492687800222242349303612316593166812068572385712225948011754664425001900716377) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((10490339695762659853229926264349779894987168771068275993217218963863651087869847992344229193432237230355110580427036229460207767603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2879067332550409985558099060914370819847064773889866848565983879492687800222242349303612316593166812068572385712225948011754664425001900716377 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (41216638172732849269114688179762805491676573497508494843314025698427636449660264498333926170888002458562509826481610913581888130008858712439774369315251681 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanH0) - ((q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanP6) / (13 : Rat))) = N3.frac (41216638172732849269114688179762805491676573497508494843314025698427636449660264498333926170888002458562509826481610913581888130008858712439774369315251681) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((10490339695762659853229926264349779894987168771068275993217218963863651087869847992344229193432237230355110580427036229460207767603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2879067332550409985558099060914370819847064773889866848565983879492687800222242349303612316593166812068572385712225948011754664425001900716377 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (41216638173049546675695233278174196388377154287691671968441911051769894676404460156358372829311399813387758175809153876010232984290151725526524578394053151 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanH0) + ((q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanP6) / (13 : Rat))) = N3.frac (41216638173049546675695233278174196388377154287691671968441911051769894676404460156358372829311399813387758175809153876010232984290151725526524578394053151) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((152233735795 : Int) * 549755813888 - (76116867897 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G002082P01AtanUp - q11EdgeS005G002082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((41216638173049546675695233278174196388377154287691671968441911051769894676404460156358372829311399813387758175809153876010232984290151725526524578394053151 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (41216638173322013742769932307158307962998994364426321342466014368769930958891293749285146806165161881709339811475569434573685832846089872817868709740976671 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanH0) + ((q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P01AtanUp - q11EdgeS005G002082P01AtanDown)) = N3.frac (41216638173322013742769932307158307962998994364426321342466014368769930958891293749285146806165161881709339811475569434573685832846089872817868709740976671) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G002082P01AtanSeries.lo = N3.frac (41216638172732849269114688179762805491676573497508494843314025698427636449660264498333926170888002458562509826481610913581888130008858712439774369315251681) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8a116922a2d3de0
  have hBridge52 : q11EdgeS005G002082P01AtanSeries.hi = N3.frac (41216638173322013742769932307158307962998994364426321342466014368769930958891293749285146806165161881709339811475569434573685832846089872817868709740976671) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8219ab5eaefa3399
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (41216638172732849269114688179762805491676573497508494843314025698427636449660264498333926170888002458562509826481610913581888130008858712439774369315251681 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (41216638172732849269114688179762805491676573497508494843314025698427636449660264498333926170888002458562509826481610913581888130008858712439774369315251681 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanH0) - ((q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanP6) / (13 : Rat))) = q11EdgeS005G002082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (41216638173322013742769932307158307962998994364426321342466014368769930958891293749285146806165161881709339811475569434573685832846089872817868709740976671 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (41216638173322013742769932307158307962998994364426321342466014368769930958891293749285146806165161881709339811475569434573685832846089872817868709740976671 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanH0) + ((q11EdgeS005G002082P01AtanDown * q11EdgeS005G002082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P01AtanUp - q11EdgeS005G002082P01AtanDown)) = q11EdgeS005G002082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_78b61c5a5d9c38bd : q11EdgeS005G002082P01AtanShifted.lo = N3.frac (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_897ec23fa5c80254 : q11EdgeS005G002082P01AtanShifted.hi = N3.frac (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanShifted_exact : atanS q11EdgeS005G002082P01AtanReduced = q11EdgeS005G002082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082P01AtanReduced q11EdgeS005G002082P01AtanRatio q11EdgeS005G002082P01AtanIndex q11EdgeS005G002082P01AtanSeries q11EdgeS005G002082P01AtanShifted
    q11EdgeS005G002082P01AtanIndex_exact q11EdgeS005G002082P01AtanRatio_exact q11EdgeS005G002082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P01AtanSeries.lo = N3.frac (41216638172732849269114688179762805491676573497508494843314025698427636449660264498333926170888002458562509826481610913581888130008858712439774369315251681) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8a116922a2d3de0
  have hBridge9 : q11EdgeS005G002082P01AtanSeries.hi = N3.frac (41216638173322013742769932307158307962998994364426321342466014368769930958891293749285146806165161881709339811475569434573685832846089872817868709740976671) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8219ab5eaefa3399
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (41216638172732849269114688179762805491676573497508494843314025698427636449660264498333926170888002458562509826481610913581888130008858712439774369315251681 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G002082P01AtanSeries.lo) = N3.frac (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (41216638173322013742769932307158307962998994364426321342466014368769930958891293749285146806165161881709339811475569434573685832846089872817868709740976671 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G002082P01AtanSeries.hi) = N3.frac (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082P01AtanShifted.lo = N3.frac (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78b61c5a5d9c38bd
  have hBridge21 : q11EdgeS005G002082P01AtanShifted.hi = N3.frac (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_897ec23fa5c80254
  have hInt22 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G002082P01AtanSeries.lo) = q11EdgeS005G002082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G002082P01AtanSeries.hi) = q11EdgeS005G002082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7b39aa50709ae8a5 : q11EdgeS005G002082P01AtanPositive.lo = N3.frac (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0ddc16d0755a3de : q11EdgeS005G002082P01AtanPositive.hi = N3.frac (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P01AtanPositive_exact : atanP q11EdgeS005G002082P01AtanMagnitude = q11EdgeS005G002082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082P01AtanMagnitude q11EdgeS005G002082P01AtanReduced q11EdgeS005G002082P01AtanShifted q11EdgeS005G002082P01AtanPositive
    q11EdgeS005G002082P01AtanReduced_exact q11EdgeS005G002082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P01AtanMagnitude = N3.frac (269901096228154234927) (272240980818750000000) := by simp only [q11EdgeS005G002082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (272240980818750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (269901096228154234927 : Int) * 1 ≤ (1 : Int) * 272240980818750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G002082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P01AtanShifted.lo = N3.frac (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78b61c5a5d9c38bd
  have hBridge10 : q11EdgeS005G002082P01AtanShifted.hi = N3.frac (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_897ec23fa5c80254
  have hBridge11 : q11EdgeS005G002082P01AtanPositive.lo = N3.frac (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b39aa50709ae8a5
  have hBridge12 : q11EdgeS005G002082P01AtanPositive.hi = N3.frac (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0ddc16d0755a3de
  have hInt13 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G002082P01AtanShifted.lo = q11EdgeS005G002082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G002082P01AtanShifted.hi = q11EdgeS005G002082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G002082P01AtanValue_exact : atanI q11EdgeS005G002082P01AtanArgument = q11EdgeS005G002082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082P01AtanArgument q11EdgeS005G002082P01AtanMagnitude q11EdgeS005G002082P01AtanPositive q11EdgeS005G002082P01AtanValue
    q11EdgeS005G002082P01AtanMagnitude_exact q11EdgeS005G002082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P01AtanArgument = N3.frac (269901096228154234927) (272240980818750000000) := by simp only [q11EdgeS005G002082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (272240980818750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 272240980818750000000 ≤ (269901096228154234927 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P01AtanPositive.lo = N3.frac (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b39aa50709ae8a5
  have hBridge10 : q11EdgeS005G002082P01AtanPositive.hi = N3.frac (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0ddc16d0755a3de
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (858808951613 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) ≤ (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2065726533737436484190078191474272871558810372216824177547387265424631086760314533558469723828421129977480404723297899806892101858776284865166073399204599438436628168704 rfl
  have hInt13 : (22315707800246326841616955266558736395404923527866703123292221409285426038430544572426614996927388112359947539420004880307008144191326451582220364692315780900003305395729 : Int) * 1099511627776 < ((858808951613 : Int)+1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26504516198754524417414299655592785158652359829452991795115617229066771066918180421782571731408657390077255668899815512932247771558070102258001617352795400561563371831295 rfl
  have hBridge14 : (rdn q11EdgeS005G002082P01AtanPositive.lo) = N3.frac (858808951613) 1099511627776 := root129_rdn_cert (858808951613 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((858808951616 : Int)-1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) < (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6703613812918955386525632490035213162655609248581695364961324560974464353179083115742332836428136840037329311802705800281278883865018838330034765405543352898579129696255 rfl
  have hInt17 : (22315707800302513944311926812334164917063442127183442050519514018537989114332009042046306731272262993952673947791322292631364876766608115293468562604990152731157234805231 : Int) * 1099511627776 ≤ (858808951616 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21866628919573005515078745357031844867555560953088120607701679933516937800499411839598708618808941680017406761820407612457860989551827548793132925346456647101420870303744 rfl
  have hBridge18 : (rup q11EdgeS005G002082P01AtanPositive.hi) = N3.frac (858808951616) 1099511627776 := root129_rup_cert (858808951616 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082P01AtanValue.lo = N3.frac (858808951613) (1099511627776) := by simp only [q11EdgeS005G002082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082P01AtanValue.hi = N3.frac (13418889869) (17179869184) := by simp only [q11EdgeS005G002082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (858808951613 : Int) * 1099511627776 = (858808951613 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082P01AtanPositive.lo) = q11EdgeS005G002082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (858808951616 : Int) * 17179869184 = (13418889869 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082P01AtanPositive.hi) = q11EdgeS005G002082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082P01 : EV := ⟨⟨((137515441353 : Rat) / 549755813888), ((275030882711 : Rat) / 1099511627776)⟩, ⟨((484647706393 : Rat) / 1099511627776), ((242323853197 : Rat) / 549755813888)⟩, ⟨((858808951613 : Rat) / 1099511627776), ((13418889869 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS005G002082P01AtU_exact : edge q11EdgeS005G002082P01U q11EdgeS005G002082Y = q11EdgeS005G002082P01 := by
  refine q11Edge082_exact q11EdgeS005G002082P01U q11EdgeS005G002082Y q11EdgeS005G002082P01LogArgument q11EdgeS005G002082P01AtanArgument q11EdgeS005G002082P01LogValue q11EdgeS005G002082P01AtanValue q11EdgeS005G002082P01
    q11EdgeS005G002082P01LogArgument_exact q11EdgeS005G002082P01AtanArgument_exact q11EdgeS005G002082P01LogValue_exact q11EdgeS005G002082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P01U = N3.frac (269901096228154234927) (246701549451343802500) := by simp only [q11EdgeS005G002082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (246701549451343802500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 246701549451343802500 ≤ (269901096228154234927 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082P01LogValue.lo = N3.frac (484647706393) (549755813888) := by simp only [q11EdgeS005G002082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082P01LogValue.hi = N3.frac (242323853197) (274877906944) := by simp only [q11EdgeS005G002082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (484647706393 : Int) * (1099511627776 : Int) = (484647706393 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.lo) = N3.frac (484647706393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (242323853197 : Int) * (549755813888 : Int) = (242323853197 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.hi) = N3.frac (242323853197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082P01AtanValue.lo = N3.frac (858808951613) (1099511627776) := by simp only [q11EdgeS005G002082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082P01AtanValue.hi = N3.frac (13418889869) (17179869184) := by simp only [q11EdgeS005G002082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((484647706393 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-614863921383 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.lo) - (1 : Rat)) = N3.frac (-614863921383) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (269901096228154234927 : Int) * (-614863921383 : Int) * (271251222212108383997384458240000 : Int) = (-165952446412413343335353440744041 : Int) * 246701549451343802500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.lo) - (1 : Rat))) = N3.frac (-165952446412413343335353440744041) (271251222212108383997384458240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (858808951613 : Int) * (3390640277651354799967305728 : Int) = (2922537391538069123414296875 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082P01AtanValue.lo) = N3.frac (2922537391538069123414296875) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-165952446412413343335353440744041 : Int) * 3390640277651354799967305728 + (2922537391538069123414296875 : Int) * 271251222212108383997384458240000) * (271251222212108383997384458240000 : Int) = (67850544910632186537790309255959 : Int) * 271251222212108383997384458240000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P01AtanValue.lo)) = N3.frac (67850544910632186537790309255959) (271251222212108383997384458240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((242323853197 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-307431960691 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.hi) - (1 : Rat)) = N3.frac (-307431960691) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (269901096228154234927 : Int) * (-307431960691 : Int) * (135625611106054191998692229120000 : Int) = (-82976223206071721119562643254557 : Int) * 246701549451343802500 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.hi) - (1 : Rat))) = N3.frac (-82976223206071721119562643254557) (135625611106054191998692229120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (52978754338302418749489152 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (13418889869 : Int) * (52978754338302418749489152 : Int) = (45664646742941846253046875 : Int) * 98680619780537521 * 17179869184 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082P01AtanValue.hi) = N3.frac (45664646742941846253046875) (52978754338302418749489152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (52978754338302418749489152 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-82976223206071721119562643254557 : Int) * 52978754338302418749489152 + (45664646742941846253046875 : Int) * 135625611106054191998692229120000) * (135625611106054191998692229120000 : Int) = (33925272455859405288237356745443 : Int) * 135625611106054191998692229120000 * 52978754338302418749489152 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P01AtanValue.hi)) = N3.frac (33925272455859405288237356745443) (135625611106054191998692229120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (271251222212108383997384458240000 : Nat) := by decide +kernel
  have hInt79 : (275030882706 : Int) * 271251222212108383997384458240000 ≤ (67850544910632186537790309255959 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (67850544910632186537790309255959 : Int) * 1099511627776 < ((275030882706 : Int)+1) * 271251222212108383997384458240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P01AtanValue.lo))) = N3.frac (275030882706) 1099511627776 := root129_rdn_cert (275030882706 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (135625611106054191998692229120000 : Nat) := by decide +kernel
  have hInt83 : ((275030882711 : Int)-1) * 135625611106054191998692229120000 < (33925272455859405288237356745443 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (33925272455859405288237356745443 : Int) * 1099511627776 ≤ (275030882711 : Int) * 135625611106054191998692229120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P01AtanValue.hi))) = N3.frac (275030882711) 1099511627776 := root129_rup_cert (275030882711 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082P01.g.lo = N3.frac (137515441353) (549755813888) := by simp only [q11EdgeS005G002082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (275030882706 : Int) * 549755813888 = (137515441353 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P01AtanValue.lo))) = q11EdgeS005G002082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082P01.g.hi = N3.frac (275030882711) (1099511627776) := by simp only [q11EdgeS005G002082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (275030882711 : Int) * 1099511627776 = (275030882711 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P01AtanValue.hi))) = q11EdgeS005G002082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082P01.l.lo = N3.frac (484647706393) (1099511627776) := by simp only [q11EdgeS005G002082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (484647706393 : Int) * 1099511627776 = (484647706393 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.lo) = q11EdgeS005G002082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082P01.l.hi = N3.frac (242323853197) (549755813888) := by simp only [q11EdgeS005G002082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (242323853197 : Int) * 549755813888 = (242323853197 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P01LogValue.hi) = q11EdgeS005G002082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082P01.a.lo = N3.frac (858808951613) (1099511627776) := by simp only [q11EdgeS005G002082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (858808951613 : Int) * 1099511627776 = (858808951613 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082P01AtanValue.lo = q11EdgeS005G002082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082P01.a.hi = N3.frac (13418889869) (17179869184) := by simp only [q11EdgeS005G002082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (13418889869 : Int) * 17179869184 = (13418889869 : Int) * 17179869184 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082P01AtanValue.hi = q11EdgeS005G002082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082P01_exact : edge (q11EdgeS005G002082X - pinnedEdge 1) q11EdgeS005G002082Y = q11EdgeS005G002082P01 := by
  rw [q11EdgeS005G002082P01U_exact]
  exact q11EdgeS005G002082P01AtU_exact

end Li2Lean.P0.Q11Data
end
