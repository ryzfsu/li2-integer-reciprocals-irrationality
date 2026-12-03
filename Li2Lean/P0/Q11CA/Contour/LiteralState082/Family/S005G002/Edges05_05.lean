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

def q11EdgeS005G002082P05U : Rat := ((146550321502482333677 : Rat) / 246701549451343802500)
def q11EdgeS005G002082P05LogArgument : Rat := ((95592148369635941267226978791483968340329 : Rat) / 60861654501693831620311373055159006250000)
def q11EdgeS005G002082P05AtanArgument : Rat := ((146550321502482333677 : Rat) / 272240980818750000000)
theorem q11EdgeS005G002082P05U_exact : q11EdgeS005G002082X - pinnedEdge 5 = q11EdgeS005G002082P05U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 32 - (28 : Int) * 493403098902687605000) * (246701549451343802500 : Int) = (146550321502482333677 : Int) * 493403098902687605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X - pinnedEdge 5) = N3.frac (146550321502482333677) (246701549451343802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082P05U = N3.frac (146550321502482333677) (246701549451343802500) := by simp only [q11EdgeS005G002082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (146550321502482333677 : Int) * 246701549451343802500 = (146550321502482333677 : Int) * 246701549451343802500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X - pinnedEdge 5) = q11EdgeS005G002082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082P05LogArgument_exact : q11EdgeS005G002082P05U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082P05LogArgument := by
  have hBridge1 : q11EdgeS005G002082P05U = N3.frac (146550321502482333677) (246701549451343802500) := by simp only [q11EdgeS005G002082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (146550321502482333677 : Int) * (146550321502482333677 : Int) * (60861654501693831620311373055159006250000 : Int) = (21476996732480935846875416291483968340329 : Int) * 246701549451343802500 * 246701549451343802500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P05U * q11EdgeS005G002082P05U) = N3.frac (21476996732480935846875416291483968340329) (60861654501693831620311373055159006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05U ^ 2) = (q11EdgeS005G002082P05U * q11EdgeS005G002082P05U) := pow_two q11EdgeS005G002082P05U
  have hBridge8 : (q11EdgeS005G002082P05U ^ 2) = N3.frac (21476996732480935846875416291483968340329) (60861654501693831620311373055159006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((21476996732480935846875416291483968340329 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 60861654501693831620311373055159006250000) * (60861654501693831620311373055159006250000 : Int) = (95592148369635941267226978791483968340329 : Int) * 60861654501693831620311373055159006250000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082P05U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (95592148369635941267226978791483968340329) (60861654501693831620311373055159006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082P05LogArgument = N3.frac (95592148369635941267226978791483968340329) (60861654501693831620311373055159006250000) := by simp only [q11EdgeS005G002082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (95592148369635941267226978791483968340329 : Int) * 60861654501693831620311373055159006250000 = (95592148369635941267226978791483968340329 : Int) * 60861654501693831620311373055159006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082P05U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082P05AtanArgument_exact : q11EdgeS005G002082P05U / q11EdgeS005G002082Y = q11EdgeS005G002082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G002082P05U = N3.frac (146550321502482333677) (246701549451343802500) := by simp only [q11EdgeS005G002082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (146550321502482333677 : Int) * 98680619780537521 * (272240980818750000000 : Int) = (146550321502482333677 : Int) * 246701549451343802500 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P05U / q11EdgeS005G002082Y) = N3.frac (146550321502482333677) (272240980818750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082P05AtanArgument = N3.frac (146550321502482333677) (272240980818750000000) := by simp only [q11EdgeS005G002082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (146550321502482333677 : Int) * 272240980818750000000 = (146550321502482333677 : Int) * 272240980818750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P05U / q11EdgeS005G002082Y) = q11EdgeS005G002082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082P05LogK : Int := 1
def q11EdgeS005G002082P05LogDown : Rat := ((863472078741 : Rat) / 1099511627776)
def q11EdgeS005G002082P05LogUp : Rat := ((431736039371 : Rat) / 549755813888)
def q11EdgeS005G002082P05LogY : Rat := ((-236039549035 : Rat) / 1962983706517)
theorem q11EdgeS005G002082P05LogK_exact : logRed q11EdgeS005G002082P05LogArgument = q11EdgeS005G002082P05LogK := by
  have hBridge1 : q11EdgeS005G002082P05LogArgument = N3.frac (95592148369635941267226978791483968340329) (60861654501693831620311373055159006250000) := by simp only [q11EdgeS005G002082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (60861654501693831620311373055159006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (20596695784807956194169630715472236953769 : Int) * 95592148369635941267226978791483968340329 + (-32350129412450028964999997114409441905061 : Int) * 60861654501693831620311373055159006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082P05LogArgument.num = (95592148369635941267226978791483968340329 : Int) ∧ q11EdgeS005G002082P05LogArgument.den = (60861654501693831620311373055159006250000 : Nat) := N3.canonical hInt2 (20596695784807956194169630715472236953769) (-32350129412450028964999997114409441905061) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 95592148369635941267226978791483968340329 := by decide +kernel
  have hInt6 : (95592148369635941267226978791483968340329 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 95592148369635941267226978791483968340329 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (95592148369635941267226978791483968340329 : Int) * 1 * (121723309003387663240622746110318012500000 : Int) = (95592148369635941267226978791483968340329 : Int) * 60861654501693831620311373055159006250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P05LogArgument / pow2z (1 : Int)) = N3.frac (95592148369635941267226978791483968340329) (121723309003387663240622746110318012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (95592148369635941267226978791483968340329 : Int) * 3 ≤ (4 : Int) * 121723309003387663240622746110318012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (121723309003387663240622746110318012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 121723309003387663240622746110318012500000 ≤ (95592148369635941267226978791483968340329 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 95592148369635941267226978791483968340329 : Int) - (Nat.log2 60861654501693831620311373055159006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G002082P05LogDown_exact : rdn (q11EdgeS005G002082P05LogArgument / pow2z q11EdgeS005G002082P05LogK) = q11EdgeS005G002082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P05LogArgument = N3.frac (95592148369635941267226978791483968340329) (60861654501693831620311373055159006250000) := by simp only [q11EdgeS005G002082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (121723309003387663240622746110318012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95592148369635941267226978791483968340329 : Int) * 1 * (121723309003387663240622746110318012500000 : Int) = (95592148369635941267226978791483968340329 : Int) * 60861654501693831620311373055159006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P05LogArgument / pow2z q11EdgeS005G002082P05LogK) = N3.frac (95592148369635941267226978791483968340329) (121723309003387663240622746110318012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (121723309003387663240622746110318012500000 : Nat) := by decide +kernel
  have hInt17 : (863472078741 : Int) * 121723309003387663240622746110318012500000 ≤ (95592148369635941267226978791483968340329 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (95592148369635941267226978791483968340329 : Int) * 1099511627776 < ((863472078741 : Int)+1) * 121723309003387663240622746110318012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082P05LogArgument / pow2z q11EdgeS005G002082P05LogK)) = N3.frac (863472078741) 1099511627776 := root129_rdn_cert (863472078741 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P05LogDown = N3.frac (863472078741) (1099511627776) := by simp only [q11EdgeS005G002082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (863472078741 : Int) * 1099511627776 = (863472078741 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082P05LogArgument / pow2z q11EdgeS005G002082P05LogK)) = q11EdgeS005G002082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P05LogUp_exact : rup (q11EdgeS005G002082P05LogArgument / pow2z q11EdgeS005G002082P05LogK) = q11EdgeS005G002082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P05LogArgument = N3.frac (95592148369635941267226978791483968340329) (60861654501693831620311373055159006250000) := by simp only [q11EdgeS005G002082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (60861654501693831620311373055159006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (121723309003387663240622746110318012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95592148369635941267226978791483968340329 : Int) * 1 * (121723309003387663240622746110318012500000 : Int) = (95592148369635941267226978791483968340329 : Int) * 60861654501693831620311373055159006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P05LogArgument / pow2z q11EdgeS005G002082P05LogK) = N3.frac (95592148369635941267226978791483968340329) (121723309003387663240622746110318012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (121723309003387663240622746110318012500000 : Nat) := by decide +kernel
  have hInt17 : ((863472078742 : Int)-1) * 121723309003387663240622746110318012500000 < (95592148369635941267226978791483968340329 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (95592148369635941267226978791483968340329 : Int) * 1099511627776 ≤ (863472078742 : Int) * 121723309003387663240622746110318012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082P05LogArgument / pow2z q11EdgeS005G002082P05LogK)) = N3.frac (863472078742) 1099511627776 := root129_rup_cert (863472078742 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P05LogUp = N3.frac (431736039371) (549755813888) := by simp only [q11EdgeS005G002082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (863472078742 : Int) * 549755813888 = (431736039371 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082P05LogArgument / pow2z q11EdgeS005G002082P05LogK)) = q11EdgeS005G002082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P05LogY_exact : logCoordinate q11EdgeS005G002082P05LogDown = q11EdgeS005G002082P05LogY := by
  have hBridge1 : q11EdgeS005G002082P05LogDown = N3.frac (863472078741) (1099511627776) := by simp only [q11EdgeS005G002082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((863472078741 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-236039549035 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082P05LogDown - (1 : Rat)) = N3.frac (-236039549035) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((863472078741 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1962983706517 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P05LogDown + (1 : Rat)) = N3.frac (1962983706517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-236039549035 : Int) * 1099511627776 * (1962983706517 : Int) = (-236039549035 : Int) * 1099511627776 * (1962983706517 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082P05LogDown - (1 : Rat)) / (q11EdgeS005G002082P05LogDown + (1 : Rat))) = N3.frac (-236039549035) (1962983706517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082P05LogDown = ((q11EdgeS005G002082P05LogDown - (1 : Rat)) / (q11EdgeS005G002082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082P05LogDown = N3.frac (-236039549035) (1962983706517) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-236039549035 : Int) * 1962983706517 = (-236039549035 : Int) * 1962983706517 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082P05LogDown = q11EdgeS005G002082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082P05LogH0 : Rat := ((591570568906219884862437905299407300407058350150928190748998930874464263361431552913361519541851697858739324031396010357647132 : Rat) / 588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157)
def q11EdgeS005G002082P05LogH1 : Rat := ((51373122557093653975867104408196872490312947722562556121092515915053686113583669065606968615813463911 : Rat) / 152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613)
def q11EdgeS005G002082P05LogH2 : Rat := ((40063254221626682219300288782257230897194733904696407704440785753017811908192 : Rat) / 198245531872859566842143328136067346680015985359982942182160180437180867121585)
def q11EdgeS005G002082P05LogH3 : Rat := ((1486674359388225739804069660115714812141822850594879 : Rat) / 10289636051331656539984516401801497221424182973014053)
def q11EdgeS005G002082P05LogH4 : Rat := ((42887787370941230995865204 : Rat) / 381477198173070739238857611)
def q11EdgeS005G002082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P05LogP1 : Rat := ((55714668708646169431225 : Rat) / 3853305032051219588271289)
def q11EdgeS005G002082P05LogP2 : Rat := ((3104124309314196620844292866148449640005000625 : Rat) / 14847959670031250418448075615875176365691461721521)
def q11EdgeS005G002082P05LogP3 : Rat := ((172945257523895573650914114690297433341306942045505529760012019515625 : Rat) / 57213717712224983215625780125849162101014714389605466719238147312317710569)
def q11EdgeS005G002082P05LogP4 : Rat := ((9635587727675338218235570696003343790784383677334126109000792759643696781962075006250390625 : Rat) / 220461906362874518805576278055903240688632175761030234794144328584859876758262901414658784954553441)
def q11EdgeS005G002082P05LogP5 : Rat := ((536843578060528214052356389117076062603480558080622885383067431705049102937995784876744339813773665730090322265625 : Rat) / 849506973163669169371515603356840869047456295910530743825619714882035470817236052282771667140402489906049305083538156455449)
def q11EdgeS005G002082P05LogP6 : Rat := ((29910062100006558526906111791102305633916763080488409938320959297812921389653697730714388719093827548233919503951948589468755859619140625 : Rat) / 3273409494454166767321553440547540905752954294645375803421522218494706326705188704840296526638349140537054391012515413831972255402103621061654303761)
theorem q11EdgeS005G002082P05LogH6_exact : hsum (q11EdgeS005G002082P05LogY ^ 2) 6 0 = q11EdgeS005G002082P05LogH6 := by
  have hBridge1 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge8 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082P05LogH5_exact : hsum (q11EdgeS005G002082P05LogY ^ 2) 5 1 = q11EdgeS005G002082P05LogH5 := by
  have hBridge1 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge8 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (55714668708646169431225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3853305032051219588271289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH6)) = q11EdgeS005G002082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P05LogY ^ 2) 5 0 q11EdgeS005G002082P05LogH6 q11EdgeS005G002082P05LogH5 q11EdgeS005G002082P05LogH6_exact hBridge32
theorem q11EdgeS005G002082P05LogH4_exact : hsum (q11EdgeS005G002082P05LogY ^ 2) 4 2 = q11EdgeS005G002082P05LogH4 := by
  have hBridge1 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge8 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P05LogH4 = N3.frac (42887787370941230995865204) (381477198173070739238857611) := by simp only [q11EdgeS005G002082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42386355352563415470984179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (55714668708646169431225 : Int) * (1 : Int) * (42386355352563415470984179 : Int) = (55714668708646169431225 : Int) * 3853305032051219588271289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH5) = N3.frac (55714668708646169431225) (42386355352563415470984179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42386355352563415470984179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (381477198173070739238857611 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42386355352563415470984179 + (55714668708646169431225 : Int) * 9) * (381477198173070739238857611 : Int) = (42887787370941230995865204 : Int) * 9 * 42386355352563415470984179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH5)) = N3.frac (42887787370941230995865204) (381477198173070739238857611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381477198173070739238857611 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (381477198173070739238857611 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42887787370941230995865204 : Int) * 381477198173070739238857611 = (42887787370941230995865204 : Int) * 381477198173070739238857611 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH5)) = q11EdgeS005G002082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P05LogY ^ 2) 4 1 q11EdgeS005G002082P05LogH5 q11EdgeS005G002082P05LogH4 q11EdgeS005G002082P05LogH5_exact hBridge32
theorem q11EdgeS005G002082P05LogH3_exact : hsum (q11EdgeS005G002082P05LogY ^ 2) 3 3 = q11EdgeS005G002082P05LogH3 := by
  have hBridge1 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge8 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P05LogH3 = N3.frac (1486674359388225739804069660115714812141822850594879) (10289636051331656539984516401801497221424182973014053) := by simp only [q11EdgeS005G002082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P05LogH4 = N3.frac (42887787370941230995865204) (381477198173070739238857611) := by simp only [q11EdgeS005G002082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (381477198173070739238857611 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1469948007333093791426359485971642460203454710430579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (55714668708646169431225 : Int) * (42887787370941230995865204 : Int) * (1469948007333093791426359485971642460203454710430579 : Int) = (2389478865018849768244310592010335991195448594900 : Int) * 3853305032051219588271289 * 381477198173070739238857611 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH4) = N3.frac (2389478865018849768244310592010335991195448594900) (1469948007333093791426359485971642460203454710430579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1469948007333093791426359485971642460203454710430579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10289636051331656539984516401801497221424182973014053 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1469948007333093791426359485971642460203454710430579 + (2389478865018849768244310592010335991195448594900 : Int) * 7) * (10289636051331656539984516401801497221424182973014053 : Int) = (1486674359388225739804069660115714812141822850594879 : Int) * 7 * 1469948007333093791426359485971642460203454710430579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH4)) = N3.frac (1486674359388225739804069660115714812141822850594879) (10289636051331656539984516401801497221424182973014053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10289636051331656539984516401801497221424182973014053 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10289636051331656539984516401801497221424182973014053 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1486674359388225739804069660115714812141822850594879 : Int) * 10289636051331656539984516401801497221424182973014053 = (1486674359388225739804069660115714812141822850594879 : Int) * 10289636051331656539984516401801497221424182973014053 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH4)) = q11EdgeS005G002082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P05LogY ^ 2) 3 2 q11EdgeS005G002082P05LogH4 q11EdgeS005G002082P05LogH3 q11EdgeS005G002082P05LogH4_exact hBridge32
theorem q11EdgeS005G002082P05LogH2_exact : hsum (q11EdgeS005G002082P05LogY ^ 2) 2 4 = q11EdgeS005G002082P05LogH2 := by
  have hBridge1 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge8 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P05LogH2 = N3.frac (40063254221626682219300288782257230897194733904696407704440785753017811908192) (198245531872859566842143328136067346680015985359982942182160180437180867121585) := by simp only [q11EdgeS005G002082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P05LogH3 = N3.frac (1486674359388225739804069660115714812141822850594879) (10289636051331656539984516401801497221424182973014053) := by simp only [q11EdgeS005G002082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10289636051331656539984516401801497221424182973014053 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39649106374571913368428665627213469336003197071996588436432036087436173424317 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (55714668708646169431225 : Int) * (1486674359388225739804069660115714812141822850594879 : Int) * (39649106374571913368428665627213469336003197071996588436432036087436173424317 : Int) = (82829569410953770174324631008752312238307366539963853601749933116327696775 : Int) * 3853305032051219588271289 * 10289636051331656539984516401801497221424182973014053 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH3) = N3.frac (82829569410953770174324631008752312238307366539963853601749933116327696775) (39649106374571913368428665627213469336003197071996588436432036087436173424317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39649106374571913368428665627213469336003197071996588436432036087436173424317 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (198245531872859566842143328136067346680015985359982942182160180437180867121585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39649106374571913368428665627213469336003197071996588436432036087436173424317 + (82829569410953770174324631008752312238307366539963853601749933116327696775 : Int) * 5) * (198245531872859566842143328136067346680015985359982942182160180437180867121585 : Int) = (40063254221626682219300288782257230897194733904696407704440785753017811908192 : Int) * 5 * 39649106374571913368428665627213469336003197071996588436432036087436173424317 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH3)) = N3.frac (40063254221626682219300288782257230897194733904696407704440785753017811908192) (198245531872859566842143328136067346680015985359982942182160180437180867121585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (198245531872859566842143328136067346680015985359982942182160180437180867121585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (198245531872859566842143328136067346680015985359982942182160180437180867121585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40063254221626682219300288782257230897194733904696407704440785753017811908192 : Int) * 198245531872859566842143328136067346680015985359982942182160180437180867121585 = (40063254221626682219300288782257230897194733904696407704440785753017811908192 : Int) * 198245531872859566842143328136067346680015985359982942182160180437180867121585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH3)) = q11EdgeS005G002082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P05LogY ^ 2) 2 3 q11EdgeS005G002082P05LogH3 q11EdgeS005G002082P05LogH2 q11EdgeS005G002082P05LogH3_exact hBridge32
theorem q11EdgeS005G002082P05LogH1_exact : hsum (q11EdgeS005G002082P05LogY ^ 2) 1 5 = q11EdgeS005G002082P05LogH1 := by
  have hBridge1 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge8 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P05LogH1 = N3.frac (51373122557093653975867104408196872490312947722562556121092515915053686113583669065606968615813463911) (152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613) := by simp only [q11EdgeS005G002082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P05LogH2 = N3.frac (40063254221626682219300288782257230897194733904696407704440785753017811908192) (198245531872859566842143328136067346680015985359982942182160180437180867121585) := by simp only [q11EdgeS005G002082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (198245531872859566842143328136067346680015985359982942182160180437180867121585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (55714668708646169431225 : Int) * (40063254221626682219300288782257230897194733904696407704440785753017811908192 : Int) * (152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 : Int) = (446422187269640131778984177283223891238915121764571883645176011951054582424938838820789291311619040 : Int) * 3853305032051219588271289 * 198245531872859566842143328136067346680015985359982942182160180437180867121585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH2) = N3.frac (446422187269640131778984177283223891238915121764571883645176011951054582424938838820789291311619040) (152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 + (446422187269640131778984177283223891238915121764571883645176011951054582424938838820789291311619040 : Int) * 3) * (152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 : Int) = (51373122557093653975867104408196872490312947722562556121092515915053686113583669065606968615813463911 : Int) * 3 * 152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH2)) = N3.frac (51373122557093653975867104408196872490312947722562556121092515915053686113583669065606968615813463911) (152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51373122557093653975867104408196872490312947722562556121092515915053686113583669065606968615813463911 : Int) * 152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 = (51373122557093653975867104408196872490312947722562556121092515915053686113583669065606968615813463911 : Int) * 152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH2)) = q11EdgeS005G002082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P05LogY ^ 2) 1 4 q11EdgeS005G002082P05LogH2 q11EdgeS005G002082P05LogH1 q11EdgeS005G002082P05LogH2_exact hBridge32
theorem q11EdgeS005G002082P05LogH0_exact : hsum (q11EdgeS005G002082P05LogY ^ 2) 0 6 = q11EdgeS005G002082P05LogH0 := by
  have hBridge1 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge8 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P05LogH0 = N3.frac (591570568906219884862437905299407300407058350150928190748998930874464263361431552913361519541851697858739324031396010357647132) (588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157) := by simp only [q11EdgeS005G002082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P05LogH1 = N3.frac (51373122557093653975867104408196872490312947722562556121092515915053686113583669065606968615813463911) (152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613) := by simp only [q11EdgeS005G002082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (55714668708646169431225 : Int) * (51373122557093653975867104408196872490312947722562556121092515915053686113583669065606968615813463911 : Int) * (588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 : Int) = (2862236503797150487977592173116578157171137084930385277844468461213682085086968681400754213552772353847155608504067934020975 : Int) * 3853305032051219588271289 * 152780101109472041532264360692740945797222097802393952712342019709307894593476190680358537973505534613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH1) = N3.frac (2862236503797150487977592173116578157171137084930385277844468461213682085086968681400754213552772353847155608504067934020975) (588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 + (2862236503797150487977592173116578157171137084930385277844468461213682085086968681400754213552772353847155608504067934020975 : Int) * 1) * (588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 : Int) = (591570568906219884862437905299407300407058350150928190748998930874464263361431552913361519541851697858739324031396010357647132 : Int) * 1 * 588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH1)) = N3.frac (591570568906219884862437905299407300407058350150928190748998930874464263361431552913361519541851697858739324031396010357647132) (588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (591570568906219884862437905299407300407058350150928190748998930874464263361431552913361519541851697858739324031396010357647132 : Int) * 588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 = (591570568906219884862437905299407300407058350150928190748998930874464263361431552913361519541851697858739324031396010357647132 : Int) * 588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P05LogY ^ 2) * q11EdgeS005G002082P05LogH1)) = q11EdgeS005G002082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P05LogY ^ 2) 0 5 q11EdgeS005G002082P05LogH1 q11EdgeS005G002082P05LogH0 q11EdgeS005G002082P05LogH1_exact hBridge32
theorem q11EdgeS005G002082P05LogP0_exact : (q11EdgeS005G002082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P05LogP0 := by
  have hBridge1 : q11EdgeS005G002082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082P05LogP1_exact : (q11EdgeS005G002082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P05LogP1 := by
  have hBridge1 : q11EdgeS005G002082P05LogP1 = N3.frac (55714668708646169431225) (3853305032051219588271289) := by simp only [q11EdgeS005G002082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge10 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (55714668708646169431225 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1 * 3853305032051219588271289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P05LogP0 * (q11EdgeS005G002082P05LogY ^ 2)) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55714668708646169431225 : Int) * 3853305032051219588271289 = (55714668708646169431225 : Int) * 3853305032051219588271289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P05LogP0 * (q11EdgeS005G002082P05LogY ^ 2)) = q11EdgeS005G002082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P05LogY ^ 2) 0 q11EdgeS005G002082P05LogP0 q11EdgeS005G002082P05LogP1 q11EdgeS005G002082P05LogP0_exact hBridge19
theorem q11EdgeS005G002082P05LogP2_exact : (q11EdgeS005G002082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P05LogP2 := by
  have hBridge1 : q11EdgeS005G002082P05LogP2 = N3.frac (3104124309314196620844292866148449640005000625) (14847959670031250418448075615875176365691461721521) := by simp only [q11EdgeS005G002082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P05LogP1 = N3.frac (55714668708646169431225) (3853305032051219588271289) := by simp only [q11EdgeS005G002082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge10 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge9.trans hBridge8
  have hInt11 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14847959670031250418448075615875176365691461721521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (55714668708646169431225 : Int) * (55714668708646169431225 : Int) * (14847959670031250418448075615875176365691461721521 : Int) = (3104124309314196620844292866148449640005000625 : Int) * 3853305032051219588271289 * 3853305032051219588271289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P05LogP1 * (q11EdgeS005G002082P05LogY ^ 2)) = N3.frac (3104124309314196620844292866148449640005000625) (14847959670031250418448075615875176365691461721521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14847959670031250418448075615875176365691461721521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14847959670031250418448075615875176365691461721521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3104124309314196620844292866148449640005000625 : Int) * 14847959670031250418448075615875176365691461721521 = (3104124309314196620844292866148449640005000625 : Int) * 14847959670031250418448075615875176365691461721521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P05LogP1 * (q11EdgeS005G002082P05LogY ^ 2)) = q11EdgeS005G002082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P05LogY ^ 2) 1 q11EdgeS005G002082P05LogP1 q11EdgeS005G002082P05LogP2 q11EdgeS005G002082P05LogP1_exact hBridge19
theorem q11EdgeS005G002082P05LogP3_exact : (q11EdgeS005G002082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P05LogP3 := by
  have hBridge1 : q11EdgeS005G002082P05LogP3 = N3.frac (172945257523895573650914114690297433341306942045505529760012019515625) (57213717712224983215625780125849162101014714389605466719238147312317710569) := by simp only [q11EdgeS005G002082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P05LogP2 = N3.frac (3104124309314196620844292866148449640005000625) (14847959670031250418448075615875176365691461721521) := by simp only [q11EdgeS005G002082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge10 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge9.trans hBridge8
  have hInt11 : (14847959670031250418448075615875176365691461721521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (57213717712224983215625780125849162101014714389605466719238147312317710569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3104124309314196620844292866148449640005000625 : Int) * (55714668708646169431225 : Int) * (57213717712224983215625780125849162101014714389605466719238147312317710569 : Int) = (172945257523895573650914114690297433341306942045505529760012019515625 : Int) * 14847959670031250418448075615875176365691461721521 * 3853305032051219588271289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P05LogP2 * (q11EdgeS005G002082P05LogY ^ 2)) = N3.frac (172945257523895573650914114690297433341306942045505529760012019515625) (57213717712224983215625780125849162101014714389605466719238147312317710569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57213717712224983215625780125849162101014714389605466719238147312317710569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (57213717712224983215625780125849162101014714389605466719238147312317710569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (172945257523895573650914114690297433341306942045505529760012019515625 : Int) * 57213717712224983215625780125849162101014714389605466719238147312317710569 = (172945257523895573650914114690297433341306942045505529760012019515625 : Int) * 57213717712224983215625780125849162101014714389605466719238147312317710569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P05LogP2 * (q11EdgeS005G002082P05LogY ^ 2)) = q11EdgeS005G002082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P05LogY ^ 2) 2 q11EdgeS005G002082P05LogP2 q11EdgeS005G002082P05LogP3 q11EdgeS005G002082P05LogP2_exact hBridge19
theorem q11EdgeS005G002082P05LogP4_exact : (q11EdgeS005G002082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P05LogP4 := by
  have hBridge1 : q11EdgeS005G002082P05LogP4 = N3.frac (9635587727675338218235570696003343790784383677334126109000792759643696781962075006250390625) (220461906362874518805576278055903240688632175761030234794144328584859876758262901414658784954553441) := by simp only [q11EdgeS005G002082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P05LogP3 = N3.frac (172945257523895573650914114690297433341306942045505529760012019515625) (57213717712224983215625780125849162101014714389605466719238147312317710569) := by simp only [q11EdgeS005G002082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge10 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge9.trans hBridge8
  have hInt11 : (57213717712224983215625780125849162101014714389605466719238147312317710569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (220461906362874518805576278055903240688632175761030234794144328584859876758262901414658784954553441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (172945257523895573650914114690297433341306942045505529760012019515625 : Int) * (55714668708646169431225 : Int) * (220461906362874518805576278055903240688632175761030234794144328584859876758262901414658784954553441 : Int) = (9635587727675338218235570696003343790784383677334126109000792759643696781962075006250390625 : Int) * 57213717712224983215625780125849162101014714389605466719238147312317710569 * 3853305032051219588271289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P05LogP3 * (q11EdgeS005G002082P05LogY ^ 2)) = N3.frac (9635587727675338218235570696003343790784383677334126109000792759643696781962075006250390625) (220461906362874518805576278055903240688632175761030234794144328584859876758262901414658784954553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (220461906362874518805576278055903240688632175761030234794144328584859876758262901414658784954553441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (220461906362874518805576278055903240688632175761030234794144328584859876758262901414658784954553441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9635587727675338218235570696003343790784383677334126109000792759643696781962075006250390625 : Int) * 220461906362874518805576278055903240688632175761030234794144328584859876758262901414658784954553441 = (9635587727675338218235570696003343790784383677334126109000792759643696781962075006250390625 : Int) * 220461906362874518805576278055903240688632175761030234794144328584859876758262901414658784954553441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P05LogP3 * (q11EdgeS005G002082P05LogY ^ 2)) = q11EdgeS005G002082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P05LogY ^ 2) 3 q11EdgeS005G002082P05LogP3 q11EdgeS005G002082P05LogP4 q11EdgeS005G002082P05LogP3_exact hBridge19
theorem q11EdgeS005G002082P05LogP5_exact : (q11EdgeS005G002082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P05LogP5 := by
  have hBridge1 : q11EdgeS005G002082P05LogP5 = N3.frac (536843578060528214052356389117076062603480558080622885383067431705049102937995784876744339813773665730090322265625) (849506973163669169371515603356840869047456295910530743825619714882035470817236052282771667140402489906049305083538156455449) := by simp only [q11EdgeS005G002082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P05LogP4 = N3.frac (9635587727675338218235570696003343790784383677334126109000792759643696781962075006250390625) (220461906362874518805576278055903240688632175761030234794144328584859876758262901414658784954553441) := by simp only [q11EdgeS005G002082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge10 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge9.trans hBridge8
  have hInt11 : (220461906362874518805576278055903240688632175761030234794144328584859876758262901414658784954553441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (849506973163669169371515603356840869047456295910530743825619714882035470817236052282771667140402489906049305083538156455449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9635587727675338218235570696003343790784383677334126109000792759643696781962075006250390625 : Int) * (55714668708646169431225 : Int) * (849506973163669169371515603356840869047456295910530743825619714882035470817236052282771667140402489906049305083538156455449 : Int) = (536843578060528214052356389117076062603480558080622885383067431705049102937995784876744339813773665730090322265625 : Int) * 220461906362874518805576278055903240688632175761030234794144328584859876758262901414658784954553441 * 3853305032051219588271289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P05LogP4 * (q11EdgeS005G002082P05LogY ^ 2)) = N3.frac (536843578060528214052356389117076062603480558080622885383067431705049102937995784876744339813773665730090322265625) (849506973163669169371515603356840869047456295910530743825619714882035470817236052282771667140402489906049305083538156455449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (849506973163669169371515603356840869047456295910530743825619714882035470817236052282771667140402489906049305083538156455449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (849506973163669169371515603356840869047456295910530743825619714882035470817236052282771667140402489906049305083538156455449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (536843578060528214052356389117076062603480558080622885383067431705049102937995784876744339813773665730090322265625 : Int) * 849506973163669169371515603356840869047456295910530743825619714882035470817236052282771667140402489906049305083538156455449 = (536843578060528214052356389117076062603480558080622885383067431705049102937995784876744339813773665730090322265625 : Int) * 849506973163669169371515603356840869047456295910530743825619714882035470817236052282771667140402489906049305083538156455449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P05LogP4 * (q11EdgeS005G002082P05LogY ^ 2)) = q11EdgeS005G002082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P05LogY ^ 2) 4 q11EdgeS005G002082P05LogP4 q11EdgeS005G002082P05LogP5 q11EdgeS005G002082P05LogP4_exact hBridge19
theorem q11EdgeS005G002082P05LogP6_exact : (q11EdgeS005G002082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P05LogP6 := by
  have hBridge1 : q11EdgeS005G002082P05LogP6 = N3.frac (29910062100006558526906111791102305633916763080488409938320959297812921389653697730714388719093827548233919503951948589468755859619140625) (3273409494454166767321553440547540905752954294645375803421522218494706326705188704840296526638349140537054391012515413831972255402103621061654303761) := by simp only [q11EdgeS005G002082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P05LogP5 = N3.frac (536843578060528214052356389117076062603480558080622885383067431705049102937995784876744339813773665730090322265625) (849506973163669169371515603356840869047456295910530743825619714882035470817236052282771667140402489906049305083538156455449) := by simp only [q11EdgeS005G002082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge10 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge9.trans hBridge8
  have hInt11 : (849506973163669169371515603356840869047456295910530743825619714882035470817236052282771667140402489906049305083538156455449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3273409494454166767321553440547540905752954294645375803421522218494706326705188704840296526638349140537054391012515413831972255402103621061654303761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (536843578060528214052356389117076062603480558080622885383067431705049102937995784876744339813773665730090322265625 : Int) * (55714668708646169431225 : Int) * (3273409494454166767321553440547540905752954294645375803421522218494706326705188704840296526638349140537054391012515413831972255402103621061654303761 : Int) = (29910062100006558526906111791102305633916763080488409938320959297812921389653697730714388719093827548233919503951948589468755859619140625 : Int) * 849506973163669169371515603356840869047456295910530743825619714882035470817236052282771667140402489906049305083538156455449 * 3853305032051219588271289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P05LogP5 * (q11EdgeS005G002082P05LogY ^ 2)) = N3.frac (29910062100006558526906111791102305633916763080488409938320959297812921389653697730714388719093827548233919503951948589468755859619140625) (3273409494454166767321553440547540905752954294645375803421522218494706326705188704840296526638349140537054391012515413831972255402103621061654303761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3273409494454166767321553440547540905752954294645375803421522218494706326705188704840296526638349140537054391012515413831972255402103621061654303761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3273409494454166767321553440547540905752954294645375803421522218494706326705188704840296526638349140537054391012515413831972255402103621061654303761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29910062100006558526906111791102305633916763080488409938320959297812921389653697730714388719093827548233919503951948589468755859619140625 : Int) * 3273409494454166767321553440547540905752954294645375803421522218494706326705188704840296526638349140537054391012515413831972255402103621061654303761 = (29910062100006558526906111791102305633916763080488409938320959297812921389653697730714388719093827548233919503951948589468755859619140625 : Int) * 3273409494454166767321553440547540905752954294645375803421522218494706326705188704840296526638349140537054391012515413831972255402103621061654303761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P05LogP5 * (q11EdgeS005G002082P05LogY ^ 2)) = q11EdgeS005G002082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P05LogY ^ 2) 5 q11EdgeS005G002082P05LogP5 q11EdgeS005G002082P05LogP6 q11EdgeS005G002082P05LogP5_exact hBridge19
def q11EdgeS005G002082P05LogPositive : QI := ⟨((496415599019 : Rat) / 1099511627776), ((496415599027 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082P05LogPositive_exact : logPos q11EdgeS005G002082P05LogArgument q11EdgeS005G002082P05LogK = q11EdgeS005G002082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082P05LogArgument q11EdgeS005G002082P05LogK q11EdgeS005G002082P05LogDown q11EdgeS005G002082P05LogUp q11EdgeS005G002082P05LogY q11EdgeS005G002082P05LogH0 q11EdgeS005G002082P05LogP6 q11EdgeS005G002082P05LogPositive
    q11EdgeS005G002082P05LogDown_exact q11EdgeS005G002082P05LogUp_exact q11EdgeS005G002082P05LogY_exact q11EdgeS005G002082P05LogH0_exact q11EdgeS005G002082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P05LogDown = N3.frac (863472078741) (1099511627776) := by simp only [q11EdgeS005G002082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P05LogUp = N3.frac (431736039371) (549755813888) := by simp only [q11EdgeS005G002082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P05LogY = N3.frac (-236039549035) (1962983706517) := by simp only [q11EdgeS005G002082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082P05LogH0 = N3.frac (591570568906219884862437905299407300407058350150928190748998930874464263361431552913361519541851697858739324031396010357647132) (588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157) := by simp only [q11EdgeS005G002082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P05LogP6 = N3.frac (29910062100006558526906111791102305633916763080488409938320959297812921389653697730714388719093827548233919503951948589468755859619140625) (3273409494454166767321553440547540905752954294645375803421522218494706326705188704840296526638349140537054391012515413831972255402103621061654303761) := by simp only [q11EdgeS005G002082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (863472078741 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1962983706517 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-236039549035 : Int) * 1 < (0 : Int) * 1962983706517 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G002082P05LogY) = N3.frac (236039549035) (1962983706517) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-236039549035) (1962983706517))
  have hInt18 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-236039549035 : Int) * (591570568906219884862437905299407300407058350150928190748998930874464263361431552913361519541851697858739324031396010357647132 : Int) * (1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169 : Int) = (-139634050307002534829479466177562135840868824900556214331062166521305682921055776961689593498581014571425905177991452466317218100941117620 : Int) * 1962983706517 * 588708332402422734374460313126290722249887213065997805471154462413250581276344584231960765328298925504892168422891942423626157 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogH0) = N3.frac (-139634050307002534829479466177562135840868824900556214331062166521305682921055776961689593498581014571425905177991452466317218100941117620) (1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-139634050307002534829479466177562135840868824900556214331062166521305682921055776961689593498581014571425905177991452466317218100941117620 : Int) * (1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169 : Int) = (-279268100614005069658958932355124271681737649801112428662124333042611365842111553923379186997162029142851810355982904932634436201882235240 : Int) * 1 * 1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogH0)) = N3.frac (-279268100614005069658958932355124271681737649801112428662124333042611365842111553923379186997162029142851810355982904932634436201882235240) (1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3273409494454166767321553440547540905752954294645375803421522218494706326705188704840296526638349140537054391012515413831972255402103621061654303761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6425649502371579436691706885108305645124609590025873120694766454991007353539161264163327974401907621885368364450977719579479028149529542310513391776492793310437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (236039549035 : Int) * (29910062100006558526906111791102305633916763080488409938320959297812921389653697730714388719093827548233919503951948589468755859619140625 : Int) * (6425649502371579436691706885108305645124609590025873120694766454991007353539161264163327974401907621885368364450977719579479028149529542310513391776492793310437 : Int) = (7059957569694393145233252540957084347378452558245421689385491397744352226609764327178027181640598348337194070403308845367709483327015719979248046875 : Int) * 1962983706517 * 3273409494454166767321553440547540905752954294645375803421522218494706326705188704840296526638349140537054391012515413831972255402103621061654303761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G002082P05LogY) * q11EdgeS005G002082P05LogP6) = N3.frac (7059957569694393145233252540957084347378452558245421689385491397744352226609764327178027181640598348337194070403308845367709483327015719979248046875) (6425649502371579436691706885108305645124609590025873120694766454991007353539161264163327974401907621885368364450977719579479028149529542310513391776492793310437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1962983706517 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-236039549035 : Int) * (-236039549035 : Int) * (3853305032051219588271289 : Int) = (55714668708646169431225 : Int) * 1962983706517 * 1962983706517 := by decide +kernel
  have hBridge37 : (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) = N3.frac (55714668708646169431225) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G002082P05LogY ^ 2) = (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogY) := pow_two q11EdgeS005G002082P05LogY
  have hBridge39 : (q11EdgeS005G002082P05LogY ^ 2) = N3.frac (55714668708646169431225) (3853305032051219588271289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3853305032051219588271289 - (55714668708646169431225 : Int) * 1) * (3853305032051219588271289 : Int) = (3797590363342573418840064 : Int) * 1 * 3853305032051219588271289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G002082P05LogY ^ 2)) = N3.frac (3797590363342573418840064) (3853305032051219588271289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6425649502371579436691706885108305645124609590025873120694766454991007353539161264163327974401907621885368364450977719579479028149529542310513391776492793310437 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3853305032051219588271289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6332741484375419158538747641759998732596222320569394239086706747013431228492826941819927752009911998704441651993429855119662134030560842463229187836233239232512 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3797590363342573418840064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (7059957569694393145233252540957084347378452558245421689385491397744352226609764327178027181640598348337194070403308845367709483327015719979248046875 : Int) * 3853305032051219588271289 * (6332741484375419158538747641759998732596222320569394239086706747013431228492826941819927752009911998704441651993429855119662134030560842463229187836233239232512 : Int) = (7059957569694393145233252540957084347378452558245421689385491397744352226609764327178027181640598348337194070403308845367709483327015719979248046875 : Int) * 6425649502371579436691706885108305645124609590025873120694766454991007353539161264163327974401907621885368364450977719579479028149529542310513391776492793310437 * (3797590363342573418840064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G002082P05LogY) * q11EdgeS005G002082P05LogP6) / ((1 : Rat) - (q11EdgeS005G002082P05LogY ^ 2))) = N3.frac (7059957569694393145233252540957084347378452558245421689385491397744352226609764327178027181640598348337194070403308845367709483327015719979248046875) (6332741484375419158538747641759998732596222320569394239086706747013431228492826941819927752009911998704441651993429855119662134030560842463229187836233239232512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6332741484375419158538747641759998732596222320569394239086706747013431228492826941819927752009911998704441651993429855119662134030560842463229187836233239232512 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3166370742187709579269373820879999366298111160284697119543353373506715614246413470909963876004955999352220825996714927559831067015280421231614593918116619616256 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (7059957569694393145233252540957084347378452558245421689385491397744352226609764327178027181640598348337194070403308845367709483327015719979248046875 : Int) * (3166370742187709579269373820879999366298111160284697119543353373506715614246413470909963876004955999352220825996714927559831067015280421231614593918116619616256 : Int) = (7059957569694393145233252540957084347378452558245421689385491397744352226609764327178027181640598348337194070403308845367709483327015719979248046875 : Int) * 1 * 6332741484375419158538747641759998732596222320569394239086706747013431228492826941819927752009911998704441651993429855119662134030560842463229187836233239232512 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G002082P05LogY) * q11EdgeS005G002082P05LogP6) / ((1 : Rat) - (q11EdgeS005G002082P05LogY ^ 2)))) = N3.frac (7059957569694393145233252540957084347378452558245421689385491397744352226609764327178027181640598348337194070403308845367709483327015719979248046875) (3166370742187709579269373820879999366298111160284697119543353373506715614246413470909963876004955999352220825996714927559831067015280421231614593918116619616256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G002082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G002082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G002082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((431736039371 : Int) * 1099511627776 - (863472078741 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G002082P05LogUp - q11EdgeS005G002082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (863472078741 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (863472078741 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (863472078741 : Int) = (1 : Int) * 1099511627776 * (863472078741 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P05LogUp - q11EdgeS005G002082P05LogDown) / q11EdgeS005G002082P05LogDown) = N3.frac (1) (863472078741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3166370742187709579269373820879999366298111160284697119543353373506715614246413470909963876004955999352220825996714927559831067015280421231614593918116619616256 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-279268100614005069658958932355124271681737649801112428662124333042611365842111553923379186997162029142851810355982904932634436201882235240 : Int) * 3166370742187709579269373820879999366298111160284697119543353373506715614246413470909963876004955999352220825996714927559831067015280421231614593918116619616256 - (7059957569694393145233252540957084347378452558245421689385491397744352226609764327178027181640598348337194070403308845367709483327015719979248046875 : Int) * 1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169) * (731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136 : Int) = (-176757641281752494093652210013413887740706101499864758675039644443916415589423403315291608682046182421823603437440984656249034814852667659287431046839347696270685 : Int) * 1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169 * 3166370742187709579269373820879999366298111160284697119543353373506715614246413470909963876004955999352220825996714927559831067015280421231614593918116619616256 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P05LogY) * q11EdgeS005G002082P05LogP6) / ((1 : Rat) - (q11EdgeS005G002082P05LogY ^ 2))))) = N3.frac (-176757641281752494093652210013413887740706101499864758675039644443916415589423403315291608682046182421823603437440984656249034814852667659287431046839347696270685) (731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G002082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (348773785326652962117779423057212759787971343052752034480340304031396535344563251390553310087749879765683656122799467213783729782357109691859708402197331968000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-176757641281752494093652210013413887740706101499864758675039644443916415589423403315291608682046182421823603437440984656249034814852667659287431046839347696270685 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136) * (348773785326652962117779423057212759787971343052752034480340304031396535344563251390553310087749879765683656122799467213783729782357109691859708402197331968000000000000000000000 : Int) = (157466954592910892243471781218165056480792442931117797161591159780340522503292459086973294611986675168528785815447157326519826936129734364025416644814981535114026836595412652031 : Int) * 731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P05LogY) * q11EdgeS005G002082P05LogP6) / ((1 : Rat) - (q11EdgeS005G002082P05LogY ^ 2))))) + ((q11EdgeS005G002082P05LogK : Rat) * L2.lo)) = N3.frac (157466954592910892243471781218165056480792442931117797161591159780340522503292459086973294611986675168528785815447157326519826936129734364025416644814981535114026836595412652031) (348773785326652962117779423057212759787971343052752034480340304031396535344563251390553310087749879765683656122799467213783729782357109691859708402197331968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3166370742187709579269373820879999366298111160284697119543353373506715614246413470909963876004955999352220825996714927559831067015280421231614593918116619616256 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-279268100614005069658958932355124271681737649801112428662124333042611365842111553923379186997162029142851810355982904932634436201882235240 : Int) * 3166370742187709579269373820879999366298111160284697119543353373506715614246413470909963876004955999352220825996714927559831067015280421231614593918116619616256 + (7059957569694393145233252540957084347378452558245421689385491397744352226609764327178027181640598348337194070403308845367709483327015719979248046875 : Int) * 1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169) * (731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136 : Int) = (-176757641278490793696453400380316125066783928531375913593130259623420318563665512586597897562889933863905647000509200995722706128292785877990349784208935098614435 : Int) * 1155624864396749870353084250882162589881792562989495683926754728154987186608143652608553656818664247138141694387173851450903429859412565169 * 3166370742187709579269373820879999366298111160284697119543353373506715614246413470909963876004955999352220825996714927559831067015280421231614593918116619616256 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P05LogY) * q11EdgeS005G002082P05LogP6) / ((1 : Rat) - (q11EdgeS005G002082P05LogY ^ 2))))) = N3.frac (-176757641278490793696453400380316125066783928531375913593130259623420318563665512586597897562889933863905647000509200995722706128292785877990349784208935098614435) (731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (863472078741 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-176757641278490793696453400380316125066783928531375913593130259623420318563665512586597897562889933863905647000509200995722706128292785877990349784208935098614435 : Int) * 863472078741 + (1 : Int) * 731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136) * (731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136 : Int) = (-176757641277643711712619207234825567314417584429266565827558692015271230236524983027424602432398418464072495795156619846435121965502728511650013682632858518258339 : Int) * 731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136 * 863472078741 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P05LogY) * q11EdgeS005G002082P05LogP6) / ((1 : Rat) - (q11EdgeS005G002082P05LogY ^ 2))))) + ((q11EdgeS005G002082P05LogUp - q11EdgeS005G002082P05LogDown) / q11EdgeS005G002082P05LogDown)) = N3.frac (-176757641277643711712619207234825567314417584429266565827558692015271230236524983027424602432398418464072495795156619846435121965502728511650013682632858518258339) (731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G002082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (348773785326652962117779423057212759787971343052752034480340304031396535344563251390553310087749879765683656122799467213783729782357109691859708402197331968000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-176757641277643711712619207234825567314417584429266565827558692015271230236524983027424602432398418464072495795156619846435121965502728511650013682632858518258339 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136) * (348773785326652962117779423057212759787971343052752034480340304031396535344563251390553310087749879765683656122799467213783729782357109691859708402197331968000000000000000000000 : Int) = (157466954594870112358067401573787196096375739908743392588673133860746210973900662458568227910354502331047911418952058089871398906189692009395775274369262271711492814834035765249 : Int) * 731431641445360912811225352623279853614863678025765034614514629280051306890921511780201655357144835850363010805241148266320976480529777304502971195084939131355136 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P05LogY) * q11EdgeS005G002082P05LogP6) / ((1 : Rat) - (q11EdgeS005G002082P05LogY ^ 2))))) + ((q11EdgeS005G002082P05LogUp - q11EdgeS005G002082P05LogDown) / q11EdgeS005G002082P05LogDown)) + ((q11EdgeS005G002082P05LogK : Rat) * L2.hi)) = N3.frac (157466954594870112358067401573787196096375739908743392588673133860746210973900662458568227910354502331047911418952058089871398906189692009395775274369262271711492814834035765249) (348773785326652962117779423057212759787971343052752034480340304031396535344563251390553310087749879765683656122799467213783729782357109691859708402197331968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (348773785326652962117779423057212759787971343052752034480340304031396535344563251390553310087749879765683656122799467213783729782357109691859708402197331968000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (496415599019 : Int) * 348773785326652962117779423057212759787971343052752034480340304031396535344563251390553310087749879765683656122799467213783729782357109691859708402197331968000000000000000000000 ≤ (157466954592910892243471781218165056480792442931117797161591159780340522503292459086973294611986675168528785815447157326519826936129734364025416644814981535114026836595412652031 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (157466954592910892243471781218165056480792442931117797161591159780340522503292459086973294611986675168528785815447157326519826936129734364025416644814981535114026836595412652031 : Int) * 1099511627776 < ((496415599019 : Int)+1) * 348773785326652962117779423057212759787971343052752034480340304031396535344563251390553310087749879765683656122799467213783729782357109691859708402197331968000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P05LogY) * q11EdgeS005G002082P05LogP6) / ((1 : Rat) - (q11EdgeS005G002082P05LogY ^ 2))))) + ((q11EdgeS005G002082P05LogK : Rat) * L2.lo))) = N3.frac (496415599019) 1099511627776 := root129_rdn_cert (496415599019 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (348773785326652962117779423057212759787971343052752034480340304031396535344563251390553310087749879765683656122799467213783729782357109691859708402197331968000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((496415599027 : Int)-1) * 348773785326652962117779423057212759787971343052752034480340304031396535344563251390553310087749879765683656122799467213783729782357109691859708402197331968000000000000000000000 < (157466954594870112358067401573787196096375739908743392588673133860746210973900662458568227910354502331047911418952058089871398906189692009395775274369262271711492814834035765249 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (157466954594870112358067401573787196096375739908743392588673133860746210973900662458568227910354502331047911418952058089871398906189692009395775274369262271711492814834035765249 : Int) * 1099511627776 ≤ (496415599027 : Int) * 348773785326652962117779423057212759787971343052752034480340304031396535344563251390553310087749879765683656122799467213783729782357109691859708402197331968000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P05LogY) * q11EdgeS005G002082P05LogP6) / ((1 : Rat) - (q11EdgeS005G002082P05LogY ^ 2))))) + ((q11EdgeS005G002082P05LogUp - q11EdgeS005G002082P05LogDown) / q11EdgeS005G002082P05LogDown)) + ((q11EdgeS005G002082P05LogK : Rat) * L2.hi))) = N3.frac (496415599027) 1099511627776 := root129_rup_cert (496415599027 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G002082P05LogPositive.lo = N3.frac (496415599019) (1099511627776) := by simp only [q11EdgeS005G002082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G002082P05LogPositive.hi = N3.frac (496415599027) (1099511627776) := by simp only [q11EdgeS005G002082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (496415599019 : Int) * 1099511627776 = (496415599019 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P05LogY) * q11EdgeS005G002082P05LogP6) / ((1 : Rat) - (q11EdgeS005G002082P05LogY ^ 2))))) + ((q11EdgeS005G002082P05LogK : Rat) * L2.lo))) = q11EdgeS005G002082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (496415599027 : Int) * 1099511627776 = (496415599027 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G002082P05LogY * q11EdgeS005G002082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P05LogY) * q11EdgeS005G002082P05LogP6) / ((1 : Rat) - (q11EdgeS005G002082P05LogY ^ 2))))) + ((q11EdgeS005G002082P05LogUp - q11EdgeS005G002082P05LogDown) / q11EdgeS005G002082P05LogDown)) + ((q11EdgeS005G002082P05LogK : Rat) * L2.hi))) = q11EdgeS005G002082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G002082P05LogValue : QI := ⟨((496415599019 : Rat) / 1099511627776), ((496415599027 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082P05LogValue_exact : logI q11EdgeS005G002082P05LogArgument = q11EdgeS005G002082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082P05LogArgument q11EdgeS005G002082P05LogK q11EdgeS005G002082P05LogPositive q11EdgeS005G002082P05LogValue q11EdgeS005G002082P05LogK_exact q11EdgeS005G002082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P05LogArgument = N3.frac (95592148369635941267226978791483968340329) (60861654501693831620311373055159006250000) := by simp only [q11EdgeS005G002082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (60861654501693831620311373055159006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 60861654501693831620311373055159006250000 < (95592148369635941267226978791483968340329 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P05LogPositive.lo = N3.frac (496415599019) (1099511627776) := by simp only [q11EdgeS005G002082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082P05LogPositive.hi = N3.frac (496415599027) (1099511627776) := by simp only [q11EdgeS005G002082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082P05LogValue.lo = N3.frac (496415599019) (1099511627776) := by simp only [q11EdgeS005G002082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082P05LogValue.hi = N3.frac (496415599027) (1099511627776) := by simp only [q11EdgeS005G002082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (496415599019 : Int) * 1099511627776 = (496415599019 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P05LogPositive.lo = q11EdgeS005G002082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (496415599027 : Int) * 1099511627776 = (496415599027 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082P05LogPositive.hi = q11EdgeS005G002082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082P05AtanMagnitude : Rat := ((146550321502482333677 : Rat) / 272240980818750000000)
def q11EdgeS005G002082P05AtanReduced : Rat := ((146550321502482333677 : Rat) / 272240980818750000000)
def q11EdgeS005G002082P05AtanRatio : Rat := ((20859662186214667354 : Rat) / 691032283139982333677)
def q11EdgeS005G002082P05AtanDown : Rat := ((33190115259 : Rat) / 1099511627776)
def q11EdgeS005G002082P05AtanUp : Rat := ((8297528815 : Rat) / 274877906944)
def q11EdgeS005G002082P05AtanIndex : Nat := 2
theorem q11EdgeS005G002082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082P05AtanArgument = q11EdgeS005G002082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082P05AtanArgument = N3.frac (146550321502482333677) (272240980818750000000) := by simp only [q11EdgeS005G002082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (272240980818750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 272240980818750000000 ≤ (146550321502482333677 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P05AtanMagnitude = N3.frac (146550321502482333677) (272240980818750000000) := by simp only [q11EdgeS005G002082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (146550321502482333677 : Int) * 272240980818750000000 = (146550321502482333677 : Int) * 272240980818750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P05AtanArgument = q11EdgeS005G002082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082P05AtanMagnitude = q11EdgeS005G002082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G002082P05AtanMagnitude = N3.frac (146550321502482333677) (272240980818750000000) := by simp only [q11EdgeS005G002082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (272240980818750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (146550321502482333677 : Int) * 1 ≤ (1 : Int) * 272240980818750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G002082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P05AtanReduced = N3.frac (146550321502482333677) (272240980818750000000) := by simp only [q11EdgeS005G002082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (146550321502482333677 : Int) * 272240980818750000000 = (146550321502482333677 : Int) * 272240980818750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P05AtanMagnitude = q11EdgeS005G002082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P05AtanIndex_exact : atIdx q11EdgeS005G002082P05AtanReduced = q11EdgeS005G002082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G002082P05AtanReduced = N3.frac (146550321502482333677) (272240980818750000000) := by simp only [q11EdgeS005G002082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 272240980818750000000 ≤ (146550321502482333677 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 272240980818750000000 ≤ (146550321502482333677 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (272240980818750000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (146550321502482333677 : Int) * 8 < (5 : Int) * 272240980818750000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G002082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G002082P05AtanIndex]
theorem q11EdgeS005G002082P05AtanRatio_exact : (q11EdgeS005G002082P05AtanReduced - (q11EdgeS005G002082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082P05AtanReduced * ((q11EdgeS005G002082P05AtanIndex : Rat) / 4)) = q11EdgeS005G002082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G002082P05AtanReduced = N3.frac (146550321502482333677) (272240980818750000000) := by simp only [q11EdgeS005G002082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G002082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G002082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G002082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((146550321502482333677 : Int) * 2 - (1 : Int) * 272240980818750000000) * (272240980818750000000 : Int) = (10429831093107333677 : Int) * 272240980818750000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082P05AtanReduced - ((q11EdgeS005G002082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (10429831093107333677) (272240980818750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (146550321502482333677 : Int) * (1 : Int) * (544481961637500000000 : Int) = (146550321502482333677 : Int) * 272240980818750000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P05AtanReduced * ((q11EdgeS005G002082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (146550321502482333677) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 544481961637500000000 + (146550321502482333677 : Int) * 1) * (544481961637500000000 : Int) = (691032283139982333677 : Int) * 1 * 544481961637500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082P05AtanReduced * ((q11EdgeS005G002082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (691032283139982333677) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (272240980818750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (691032283139982333677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (691032283139982333677 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (10429831093107333677 : Int) * 544481961637500000000 * (691032283139982333677 : Int) = (20859662186214667354 : Int) * 272240980818750000000 * (691032283139982333677 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082P05AtanReduced - ((q11EdgeS005G002082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P05AtanReduced * ((q11EdgeS005G002082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20859662186214667354) (691032283139982333677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082P05AtanRatio = N3.frac (20859662186214667354) (691032283139982333677) := by simp only [q11EdgeS005G002082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (691032283139982333677 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (691032283139982333677 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (20859662186214667354 : Int) * 691032283139982333677 = (20859662186214667354 : Int) * 691032283139982333677 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082P05AtanReduced - ((q11EdgeS005G002082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P05AtanReduced * ((q11EdgeS005G002082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082P05AtanDown_exact : rdn q11EdgeS005G002082P05AtanRatio = q11EdgeS005G002082P05AtanDown := by
  have hBridge1 : q11EdgeS005G002082P05AtanRatio = N3.frac (20859662186214667354) (691032283139982333677) := by simp only [q11EdgeS005G002082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (691032283139982333677 : Nat) := by decide +kernel
  have hInt3 : (33190115259 : Int) * 691032283139982333677 ≤ (20859662186214667354 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (20859662186214667354 : Int) * 1099511627776 < ((33190115259 : Int)+1) * 691032283139982333677 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082P05AtanRatio) = N3.frac (33190115259) 1099511627776 := root129_rdn_cert (33190115259 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33190115259 : Int) * 1099511627776 = (33190115259 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082P05AtanRatio) = q11EdgeS005G002082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082P05AtanUp_exact : rup q11EdgeS005G002082P05AtanRatio = q11EdgeS005G002082P05AtanUp := by
  have hBridge1 : q11EdgeS005G002082P05AtanRatio = N3.frac (20859662186214667354) (691032283139982333677) := by simp only [q11EdgeS005G002082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (691032283139982333677 : Nat) := by decide +kernel
  have hInt3 : ((33190115260 : Int)-1) * 691032283139982333677 < (20859662186214667354 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (20859662186214667354 : Int) * 1099511627776 ≤ (33190115260 : Int) * 691032283139982333677 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082P05AtanRatio) = N3.frac (33190115260) 1099511627776 := root129_rup_cert (33190115260 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P05AtanUp = N3.frac (8297528815) (274877906944) := by simp only [q11EdgeS005G002082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33190115260 : Int) * 274877906944 = (8297528815 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082P05AtanRatio) = q11EdgeS005G002082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082P05AtanH0 : Rat := ((141980629106074493194286242479428879085423123272971542200352259100966849381567331547608590985810874978141369421956577469091 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G002082P05AtanH1 : Rat := ((117415099859719526510498447750052461445814621280280087545733122909329737300615785658507621451804207 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G002082P05AtanH2 : Rat := ((19422676934536115399105897393941716648394347635246188782017503123005366611 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G002082P05AtanH3 : Rat := ((16065132789047452426710963819791250328699535260695 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G002082P05AtanH4 : Rat := ((13288269762002769580034207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G002082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P05AtanP1 : Rat := ((1101583750905704637081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G002082P05AtanP2 : Rat := ((1213486760259481521836454957130025920200561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G002082P05AtanP3 : Rat := ((1336757297041051213683721103505495204354788277867122167237602441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G002082P05AtanP4 : Rat := ((1472550117325052382493708611801870755988229372538245886663960105185756657122464714721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G002082P05AtanP5 : Rat := ((1622137281639566642049324422591777800414626334590014313615896501094243309809957208914521041968611503169401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G002082P05AtanP6 : Rat := ((1786920071192497227886526072592632518812211622645544275840749518127356505988883805825331059845756420221604890105274213969158481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G002082P05AtanH6_exact : hsum (-q11EdgeS005G002082P05AtanDown ^ 2) 6 0 = q11EdgeS005G002082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge8 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (-1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082P05AtanH5_exact : hsum (-q11EdgeS005G002082P05AtanDown ^ 2) 5 1 = q11EdgeS005G002082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge8 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (-1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1101583750905704637081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH6)) = q11EdgeS005G002082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P05AtanDown ^ 2) 5 0 q11EdgeS005G002082P05AtanH6 q11EdgeS005G002082P05AtanH5 q11EdgeS005G002082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e582c1af080eb100 : q11EdgeS005G002082P05AtanH4 = N3.frac (13288269762002769580034207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanH4_exact : hsum (-q11EdgeS005G002082P05AtanDown ^ 2) 4 2 = q11EdgeS005G002082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge8 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (-1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P05AtanH4 = N3.frac (13288269762002769580034207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e582c1af080eb100
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1101583750905704637081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1101583750905704637081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH5) = N3.frac (-1101583750905704637081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1101583750905704637081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288269762002769580034207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH5)) = N3.frac (13288269762002769580034207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288269762002769580034207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288269762002769580034207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH5)) = q11EdgeS005G002082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P05AtanDown ^ 2) 4 1 q11EdgeS005G002082P05AtanH5 q11EdgeS005G002082P05AtanH4 q11EdgeS005G002082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bac145ef488f77e3 : q11EdgeS005G002082P05AtanH3 = N3.frac (16065132789047452426710963819791250328699535260695) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanH3_exact : hsum (-q11EdgeS005G002082P05AtanDown ^ 2) 3 3 = q11EdgeS005G002082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge8 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (-1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P05AtanH3 = N3.frac (16065132789047452426710963819791250328699535260695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bac145ef488f77e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P05AtanH4 = N3.frac (13288269762002769580034207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e582c1af080eb100
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1101583750905704637081 : Int) * (13288269762002769580034207 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1626460227497096218509905726837555359388958863 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH4) = N3.frac (-1626460227497096218509905726837555359388958863) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1626460227497096218509905726837555359388958863 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16065132789047452426710963819791250328699535260695 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH4)) = N3.frac (16065132789047452426710963819791250328699535260695) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16065132789047452426710963819791250328699535260695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16065132789047452426710963819791250328699535260695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH4)) = q11EdgeS005G002082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P05AtanDown ^ 2) 3 2 q11EdgeS005G002082P05AtanH4 q11EdgeS005G002082P05AtanH3 q11EdgeS005G002082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9922dff782de4543 : q11EdgeS005G002082P05AtanH2 = N3.frac (19422676934536115399105897393941716648394347635246188782017503123005366611) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanH2_exact : hsum (-q11EdgeS005G002082P05AtanDown ^ 2) 2 4 = q11EdgeS005G002082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge8 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (-1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P05AtanH2 = N3.frac (19422676934536115399105897393941716648394347635246188782017503123005366611) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9922dff782de4543
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P05AtanH3 = N3.frac (16065132789047452426710963819791250328699535260695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bac145ef488f77e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1101583750905704637081 : Int) * (16065132789047452426710963819791250328699535260695 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-2528155605222445262075022846077405141595046077123951464033018242690185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH3) = N3.frac (-2528155605222445262075022846077405141595046077123951464033018242690185) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-2528155605222445262075022846077405141595046077123951464033018242690185 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19422676934536115399105897393941716648394347635246188782017503123005366611 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH3)) = N3.frac (19422676934536115399105897393941716648394347635246188782017503123005366611) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19422676934536115399105897393941716648394347635246188782017503123005366611 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19422676934536115399105897393941716648394347635246188782017503123005366611 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH3)) = q11EdgeS005G002082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P05AtanDown ^ 2) 2 3 q11EdgeS005G002082P05AtanH3 q11EdgeS005G002082P05AtanH2 q11EdgeS005G002082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c91f3182dc39a968 : q11EdgeS005G002082P05AtanH1 = N3.frac (117415099859719526510498447750052461445814621280280087545733122909329737300615785658507621451804207) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanH1_exact : hsum (-q11EdgeS005G002082P05AtanDown ^ 2) 1 5 = q11EdgeS005G002082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge8 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (-1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P05AtanH1 = N3.frac (117415099859719526510498447750052461445814621280280087545733122909329737300615785658507621451804207) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c91f3182dc39a968
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P05AtanH2 = N3.frac (19422676934536115399105897393941716648394347635246188782017503123005366611) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9922dff782de4543
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1101583750905704637081 : Int) * (19422676934536115399105897393941716648394347635246188782017503123005366611 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-21395705310176007075915363090968285778042483111938267118055173630782539106481530918431109902491 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH2) = N3.frac (-21395705310176007075915363090968285778042483111938267118055173630782539106481530918431109902491) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-21395705310176007075915363090968285778042483111938267118055173630782539106481530918431109902491 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117415099859719526510498447750052461445814621280280087545733122909329737300615785658507621451804207 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH2)) = N3.frac (117415099859719526510498447750052461445814621280280087545733122909329737300615785658507621451804207) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117415099859719526510498447750052461445814621280280087545733122909329737300615785658507621451804207 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117415099859719526510498447750052461445814621280280087545733122909329737300615785658507621451804207 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH2)) = q11EdgeS005G002082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P05AtanDown ^ 2) 1 4 q11EdgeS005G002082P05AtanH2 q11EdgeS005G002082P05AtanH1 q11EdgeS005G002082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b44d05e05162344f : q11EdgeS005G002082P05AtanH0 = N3.frac (141980629106074493194286242479428879085423123272971542200352259100966849381567331547608590985810874978141369421956577469091) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanH0_exact : hsum (-q11EdgeS005G002082P05AtanDown ^ 2) 0 6 = q11EdgeS005G002082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge8 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (-1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P05AtanH0 = N3.frac (141980629106074493194286242479428879085423123272971542200352259100966849381567331547608590985810874978141369421956577469091) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b44d05e05162344f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P05AtanH1 = N3.frac (117415099859719526510498447750052461445814621280280087545733122909329737300615785658507621451804207) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c91f3182dc39a968
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1101583750905704637081 : Int) * (117415099859719526510498447750052461445814621280280087545733122909329737300615785658507621451804207 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-43114188705479236789311980736774002710695332635751005334005508768769829358934157021903444596705750833305036544534666589 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH1) = N3.frac (-43114188705479236789311980736774002710695332635751005334005508768769829358934157021903444596705750833305036544534666589) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-43114188705479236789311980736774002710695332635751005334005508768769829358934157021903444596705750833305036544534666589 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141980629106074493194286242479428879085423123272971542200352259100966849381567331547608590985810874978141369421956577469091 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH1)) = N3.frac (141980629106074493194286242479428879085423123272971542200352259100966849381567331547608590985810874978141369421956577469091) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141980629106074493194286242479428879085423123272971542200352259100966849381567331547608590985810874978141369421956577469091 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141980629106074493194286242479428879085423123272971542200352259100966849381567331547608590985810874978141369421956577469091 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P05AtanDown ^ 2)) * q11EdgeS005G002082P05AtanH1)) = q11EdgeS005G002082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P05AtanDown ^ 2) 0 5 q11EdgeS005G002082P05AtanH1 q11EdgeS005G002082P05AtanH0 q11EdgeS005G002082P05AtanH1_exact hBridge33
theorem q11EdgeS005G002082P05AtanP0_exact : (q11EdgeS005G002082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G002082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ace6ae9f3fe01b7b : q11EdgeS005G002082P05AtanP1 = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanP1_exact : (q11EdgeS005G002082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G002082P05AtanP1 = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ace6ae9f3fe01b7b
  have hBridge2 : q11EdgeS005G002082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge10 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1101583750905704637081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P05AtanP0 * (q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1101583750905704637081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1101583750905704637081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P05AtanP0 * (q11EdgeS005G002082P05AtanDown ^ 2)) = q11EdgeS005G002082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P05AtanDown ^ 2) 0 q11EdgeS005G002082P05AtanP0 q11EdgeS005G002082P05AtanP1 q11EdgeS005G002082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_493dd2b0bb62fc6f : q11EdgeS005G002082P05AtanP2 = N3.frac (1213486760259481521836454957130025920200561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanP2_exact : (q11EdgeS005G002082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G002082P05AtanP2 = N3.frac (1213486760259481521836454957130025920200561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_493dd2b0bb62fc6f
  have hBridge2 : q11EdgeS005G002082P05AtanP1 = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ace6ae9f3fe01b7b
  have hBridge3 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge10 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1101583750905704637081 : Int) * (1101583750905704637081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1213486760259481521836454957130025920200561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P05AtanP1 * (q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (1213486760259481521836454957130025920200561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1213486760259481521836454957130025920200561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1213486760259481521836454957130025920200561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P05AtanP1 * (q11EdgeS005G002082P05AtanDown ^ 2)) = q11EdgeS005G002082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P05AtanDown ^ 2) 1 q11EdgeS005G002082P05AtanP1 q11EdgeS005G002082P05AtanP2 q11EdgeS005G002082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_903592d7aa99bf74 : q11EdgeS005G002082P05AtanP3 = N3.frac (1336757297041051213683721103505495204354788277867122167237602441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanP3_exact : (q11EdgeS005G002082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G002082P05AtanP3 = N3.frac (1336757297041051213683721103505495204354788277867122167237602441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_903592d7aa99bf74
  have hBridge2 : q11EdgeS005G002082P05AtanP2 = N3.frac (1213486760259481521836454957130025920200561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_493dd2b0bb62fc6f
  have hBridge3 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge10 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1213486760259481521836454957130025920200561 : Int) * (1101583750905704637081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1336757297041051213683721103505495204354788277867122167237602441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P05AtanP2 * (q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (1336757297041051213683721103505495204354788277867122167237602441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1336757297041051213683721103505495204354788277867122167237602441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1336757297041051213683721103505495204354788277867122167237602441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P05AtanP2 * (q11EdgeS005G002082P05AtanDown ^ 2)) = q11EdgeS005G002082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P05AtanDown ^ 2) 2 q11EdgeS005G002082P05AtanP2 q11EdgeS005G002082P05AtanP3 q11EdgeS005G002082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_318e554cb222f2b6 : q11EdgeS005G002082P05AtanP4 = N3.frac (1472550117325052382493708611801870755988229372538245886663960105185756657122464714721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanP4_exact : (q11EdgeS005G002082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G002082P05AtanP4 = N3.frac (1472550117325052382493708611801870755988229372538245886663960105185756657122464714721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_318e554cb222f2b6
  have hBridge2 : q11EdgeS005G002082P05AtanP3 = N3.frac (1336757297041051213683721103505495204354788277867122167237602441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_903592d7aa99bf74
  have hBridge3 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge10 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1336757297041051213683721103505495204354788277867122167237602441 : Int) * (1101583750905704637081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1472550117325052382493708611801870755988229372538245886663960105185756657122464714721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P05AtanP3 * (q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (1472550117325052382493708611801870755988229372538245886663960105185756657122464714721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1472550117325052382493708611801870755988229372538245886663960105185756657122464714721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1472550117325052382493708611801870755988229372538245886663960105185756657122464714721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P05AtanP3 * (q11EdgeS005G002082P05AtanDown ^ 2)) = q11EdgeS005G002082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P05AtanDown ^ 2) 3 q11EdgeS005G002082P05AtanP3 q11EdgeS005G002082P05AtanP4 q11EdgeS005G002082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2afc8776d4a83670 : q11EdgeS005G002082P05AtanP5 = N3.frac (1622137281639566642049324422591777800414626334590014313615896501094243309809957208914521041968611503169401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanP5_exact : (q11EdgeS005G002082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G002082P05AtanP5 = N3.frac (1622137281639566642049324422591777800414626334590014313615896501094243309809957208914521041968611503169401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2afc8776d4a83670
  have hBridge2 : q11EdgeS005G002082P05AtanP4 = N3.frac (1472550117325052382493708611801870755988229372538245886663960105185756657122464714721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_318e554cb222f2b6
  have hBridge3 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge10 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1472550117325052382493708611801870755988229372538245886663960105185756657122464714721 : Int) * (1101583750905704637081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1622137281639566642049324422591777800414626334590014313615896501094243309809957208914521041968611503169401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P05AtanP4 * (q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (1622137281639566642049324422591777800414626334590014313615896501094243309809957208914521041968611503169401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1622137281639566642049324422591777800414626334590014313615896501094243309809957208914521041968611503169401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1622137281639566642049324422591777800414626334590014313615896501094243309809957208914521041968611503169401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P05AtanP4 * (q11EdgeS005G002082P05AtanDown ^ 2)) = q11EdgeS005G002082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P05AtanDown ^ 2) 4 q11EdgeS005G002082P05AtanP4 q11EdgeS005G002082P05AtanP5 q11EdgeS005G002082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b13623ee9fa69f02 : q11EdgeS005G002082P05AtanP6 = N3.frac (1786920071192497227886526072592632518812211622645544275840749518127356505988883805825331059845756420221604890105274213969158481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanP6_exact : (q11EdgeS005G002082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G002082P05AtanP6 = N3.frac (1786920071192497227886526072592632518812211622645544275840749518127356505988883805825331059845756420221604890105274213969158481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b13623ee9fa69f02
  have hBridge2 : q11EdgeS005G002082P05AtanP5 = N3.frac (1622137281639566642049324422591777800414626334590014313615896501094243309809957208914521041968611503169401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2afc8776d4a83670
  have hBridge3 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33190115259 : Int) * (33190115259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1101583750905704637081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P05AtanDown ^ 2) = (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanDown) := pow_two q11EdgeS005G002082P05AtanDown
  have hBridge10 : (q11EdgeS005G002082P05AtanDown ^ 2) = N3.frac (1101583750905704637081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1622137281639566642049324422591777800414626334590014313615896501094243309809957208914521041968611503169401 : Int) * (1101583750905704637081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1786920071192497227886526072592632518812211622645544275840749518127356505988883805825331059845756420221604890105274213969158481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P05AtanP5 * (q11EdgeS005G002082P05AtanDown ^ 2)) = N3.frac (1786920071192497227886526072592632518812211622645544275840749518127356505988883805825331059845756420221604890105274213969158481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1786920071192497227886526072592632518812211622645544275840749518127356505988883805825331059845756420221604890105274213969158481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1786920071192497227886526072592632518812211622645544275840749518127356505988883805825331059845756420221604890105274213969158481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P05AtanP5 * (q11EdgeS005G002082P05AtanDown ^ 2)) = q11EdgeS005G002082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P05AtanDown ^ 2) 5 q11EdgeS005G002082P05AtanP5 q11EdgeS005G002082P05AtanP6 q11EdgeS005G002082P05AtanP5_exact hBridge19
def q11EdgeS005G002082P05AtanSeries : QI := ⟨((74059514753871300976433401724141394275765644247127734065083459081804666464203881085193149954752648876387561180976462155865506037602052263084528464153804889027 : Rat) / (715 * 2 ^ 520)), ((74059514756103351196433225312944177837722854981208369904985880303222516882309660098364806323361671241769102425148199470028685281673026344293289352266812138557 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G002082P05AtanShifted : QI := ⟨((115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051 : Rat) / (68187713623046875 * 2 ^ 520)), ((23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS005G002082P05AtanPositive : QI := ⟨((115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051 : Rat) / (68187713623046875 * 2 ^ 520)), ((23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS005G002082P05AtanValue : QI := ⟨((542965977013 : Rat) / 1099511627776), ((542965977015 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3564db23166f51fa : q11EdgeS005G002082P05AtanSeries.lo = N3.frac (74059514753871300976433401724141394275765644247127734065083459081804666464203881085193149954752648876387561180976462155865506037602052263084528464153804889027) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24524d6b8af28435 : q11EdgeS005G002082P05AtanSeries.hi = N3.frac (74059514756103351196433225312944177837722854981208369904985880303222516882309660098364806323361671241769102425148199470028685281673026344293289352266812138557) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanSeries_exact : atser q11EdgeS005G002082P05AtanRatio = q11EdgeS005G002082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082P05AtanRatio q11EdgeS005G002082P05AtanDown q11EdgeS005G002082P05AtanUp q11EdgeS005G002082P05AtanH0 q11EdgeS005G002082P05AtanP6 q11EdgeS005G002082P05AtanSeries
    q11EdgeS005G002082P05AtanDown_exact q11EdgeS005G002082P05AtanUp_exact q11EdgeS005G002082P05AtanH0_exact q11EdgeS005G002082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P05AtanDown = N3.frac (33190115259) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P05AtanUp = N3.frac (8297528815) (274877906944) := by simp only [q11EdgeS005G002082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P05AtanH0 = N3.frac (141980629106074493194286242479428879085423123272971542200352259100966849381567331547608590985810874978141369421956577469091) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b44d05e05162344f
  have hBridge7 : q11EdgeS005G002082P05AtanP6 = N3.frac (1786920071192497227886526072592632518812211622645544275840749518127356505988883805825331059845756420221604890105274213969158481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b13623ee9fa69f02
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33190115259 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G002082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (33190115259 : Int) * (141980629106074493194286242479428879085423123272971542200352259100966849381567331547608590985810874978141369421956577469091 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (4712353444575942566158371468130266433338367968213690805056673949962121449312312604134195980637651374100151156710837011492292799959569 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanH0) = N3.frac (4712353444575942566158371468130266433338367968213690805056673949962121449312312604134195980637651374100151156710837011492292799959569) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33190115259 : Int) * (1786920071192497227886526072592632518812211622645544275840749518127356505988883805825331059845756420221604890105274213969158481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (59308083121499468569591789322458074253608789532305029017942165635595672274754577288101313498113282349194304624552079805436997855627361579 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanP6) = N3.frac (59308083121499468569591789322458074253608789532305029017942165635595672274754577288101313498113282349194304624552079805436997855627361579) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (59308083121499468569591789322458074253608789532305029017942165635595672274754577288101313498113282349194304624552079805436997855627361579 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (59308083121499468569591789322458074253608789532305029017942165635595672274754577288101313498113282349194304624552079805436997855627361579 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanP6) / (13 : Rat)) = N3.frac (59308083121499468569591789322458074253608789532305029017942165635595672274754577288101313498113282349194304624552079805436997855627361579) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((4712353444575942566158371468130266433338367968213690805056673949962121449312312604134195980637651374100151156710837011492292799959569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (59308083121499468569591789322458074253608789532305029017942165635595672274754577288101313498113282349194304624552079805436997855627361579 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (74059514753871300976433401724141394275765644247127734065083459081804666464203881085193149954752648876387561180976462155865506037602052263084528464153804889027 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanH0) - ((q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanP6) / (13 : Rat))) = N3.frac (74059514753871300976433401724141394275765644247127734065083459081804666464203881085193149954752648876387561180976462155865506037602052263084528464153804889027) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((4712353444575942566158371468130266433338367968213690805056673949962121449312312604134195980637651374100151156710837011492292799959569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (59308083121499468569591789322458074253608789532305029017942165635595672274754577288101313498113282349194304624552079805436997855627361579 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (74059514753871300982957290867506335818420741072598122232980425930358219656177519305108673904975652378078705665768923214276879546302781041682598228272814662717 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanH0) + ((q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanP6) / (13 : Rat))) = N3.frac (74059514753871300982957290867506335818420741072598122232980425930358219656177519305108673904975652378078705665768923214276879546302781041682598228272814662717) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((8297528815 : Int) * 1099511627776 - (33190115259 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G002082P05AtanUp - q11EdgeS005G002082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((74059514753871300982957290867506335818420741072598122232980425930358219656177519305108673904975652378078705665768923214276879546302781041682598228272814662717 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (74059514756103351196433225312944177837722854981208369904985880303222516882309660098364806323361671241769102425148199470028685281673026344293289352266812138557 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanH0) + ((q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P05AtanUp - q11EdgeS005G002082P05AtanDown)) = N3.frac (74059514756103351196433225312944177837722854981208369904985880303222516882309660098364806323361671241769102425148199470028685281673026344293289352266812138557) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G002082P05AtanSeries.lo = N3.frac (74059514753871300976433401724141394275765644247127734065083459081804666464203881085193149954752648876387561180976462155865506037602052263084528464153804889027) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3564db23166f51fa
  have hBridge52 : q11EdgeS005G002082P05AtanSeries.hi = N3.frac (74059514756103351196433225312944177837722854981208369904985880303222516882309660098364806323361671241769102425148199470028685281673026344293289352266812138557) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24524d6b8af28435
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (74059514753871300976433401724141394275765644247127734065083459081804666464203881085193149954752648876387561180976462155865506037602052263084528464153804889027 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (74059514753871300976433401724141394275765644247127734065083459081804666464203881085193149954752648876387561180976462155865506037602052263084528464153804889027 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanH0) - ((q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanP6) / (13 : Rat))) = q11EdgeS005G002082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (74059514756103351196433225312944177837722854981208369904985880303222516882309660098364806323361671241769102425148199470028685281673026344293289352266812138557 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (74059514756103351196433225312944177837722854981208369904985880303222516882309660098364806323361671241769102425148199470028685281673026344293289352266812138557 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanH0) + ((q11EdgeS005G002082P05AtanDown * q11EdgeS005G002082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P05AtanUp - q11EdgeS005G002082P05AtanDown)) = q11EdgeS005G002082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c33196c25276c486 : q11EdgeS005G002082P05AtanShifted.lo = N3.frac (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be2573f47bd19252 : q11EdgeS005G002082P05AtanShifted.hi = N3.frac (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanShifted_exact : atanS q11EdgeS005G002082P05AtanReduced = q11EdgeS005G002082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082P05AtanReduced q11EdgeS005G002082P05AtanRatio q11EdgeS005G002082P05AtanIndex q11EdgeS005G002082P05AtanSeries q11EdgeS005G002082P05AtanShifted
    q11EdgeS005G002082P05AtanIndex_exact q11EdgeS005G002082P05AtanRatio_exact q11EdgeS005G002082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P05AtanSeries.lo = N3.frac (74059514753871300976433401724141394275765644247127734065083459081804666464203881085193149954752648876387561180976462155865506037602052263084528464153804889027) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3564db23166f51fa
  have hBridge9 : q11EdgeS005G002082P05AtanSeries.hi = N3.frac (74059514756103351196433225312944177837722854981208369904985880303222516882309660098364806323361671241769102425148199470028685281673026344293289352266812138557) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24524d6b8af28435
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (74059514753871300976433401724141394275765644247127734065083459081804666464203881085193149954752648876387561180976462155865506037602052263084528464153804889027 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G002082P05AtanSeries.lo) = N3.frac (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (74059514756103351196433225312944177837722854981208369904985880303222516882309660098364806323361671241769102425148199470028685281673026344293289352266812138557 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G002082P05AtanSeries.hi) = N3.frac (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082P05AtanShifted.lo = N3.frac (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c33196c25276c486
  have hBridge21 : q11EdgeS005G002082P05AtanShifted.hi = N3.frac (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be2573f47bd19252
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G002082P05AtanSeries.lo) = q11EdgeS005G002082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G002082P05AtanSeries.hi) = q11EdgeS005G002082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4c63e2c5fb953689 : q11EdgeS005G002082P05AtanPositive.lo = N3.frac (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9fc8750567349e9e : q11EdgeS005G002082P05AtanPositive.hi = N3.frac (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P05AtanPositive_exact : atanP q11EdgeS005G002082P05AtanMagnitude = q11EdgeS005G002082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082P05AtanMagnitude q11EdgeS005G002082P05AtanReduced q11EdgeS005G002082P05AtanShifted q11EdgeS005G002082P05AtanPositive
    q11EdgeS005G002082P05AtanReduced_exact q11EdgeS005G002082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P05AtanMagnitude = N3.frac (146550321502482333677) (272240980818750000000) := by simp only [q11EdgeS005G002082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (272240980818750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (146550321502482333677 : Int) * 1 ≤ (1 : Int) * 272240980818750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G002082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P05AtanShifted.lo = N3.frac (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c33196c25276c486
  have hBridge10 : q11EdgeS005G002082P05AtanShifted.hi = N3.frac (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be2573f47bd19252
  have hBridge11 : q11EdgeS005G002082P05AtanPositive.lo = N3.frac (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c63e2c5fb953689
  have hBridge12 : q11EdgeS005G002082P05AtanPositive.hi = N3.frac (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fc8750567349e9e
  have hInt13 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G002082P05AtanShifted.lo = q11EdgeS005G002082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt19 : (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G002082P05AtanShifted.hi = q11EdgeS005G002082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G002082P05AtanValue_exact : atanI q11EdgeS005G002082P05AtanArgument = q11EdgeS005G002082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082P05AtanArgument q11EdgeS005G002082P05AtanMagnitude q11EdgeS005G002082P05AtanPositive q11EdgeS005G002082P05AtanValue
    q11EdgeS005G002082P05AtanMagnitude_exact q11EdgeS005G002082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P05AtanArgument = N3.frac (146550321502482333677) (272240980818750000000) := by simp only [q11EdgeS005G002082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (272240980818750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 272240980818750000000 ≤ (146550321502482333677 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P05AtanPositive.lo = N3.frac (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c63e2c5fb953689
  have hBridge10 : q11EdgeS005G002082P05AtanPositive.hi = N3.frac (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fc8750567349e9e
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (542965977013 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15671467859059617556500796848151143669077544703252852194717951569385519653147835626379048744870369380836583102971677516881080206831638891689050647418485935307812330931224576 rfl
  have hInt13 : (115578396311014692277362245994821423281572223636586968348156958298276810929907643356406502606446641444482318648807245687377629982144967039554234373353349870064368113103508051 : Int) * 1099511627776 < ((542965977013 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 218375960605514526149442266475022195714412361588826280253337381249488046789786395047774762856431777855451814812148867560277953636199166711623939075221898064692187669068775423 rfl
  have hBridge14 : (rdn q11EdgeS005G002082P05AtanPositive.lo) = N3.frac (542965977013) 1099511627776 := root129_rdn_cert (542965977013 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((542965977015 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3134293760095368968735064849605005439031896276934503676095328433088741083031797880738353381209769710910620962084718486211202676520822361629760767061263400730659940688986111 rfl
  have hInt17 : (23115679262245511434874113718318141249161567687784774840191775348414576245848706628812857376618339908540921667301660000924003983249089013531365215712671811737425685897260937 : Int) * 1099511627776 ≤ (542965977015 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43675191932819459772453547815029662437666084981481322813515738130685972205555048254092408939050659736347058620939390529220604092085338759032837177466813399269340059311013888 rfl
  have hBridge18 : (rup q11EdgeS005G002082P05AtanPositive.hi) = N3.frac (542965977015) 1099511627776 := root129_rup_cert (542965977015 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082P05AtanValue.lo = N3.frac (542965977013) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082P05AtanValue.hi = N3.frac (542965977015) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (542965977013 : Int) * 1099511627776 = (542965977013 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082P05AtanPositive.lo) = q11EdgeS005G002082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (542965977015 : Int) * 1099511627776 = (542965977015 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082P05AtanPositive.hi) = q11EdgeS005G002082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082P05 : EV := ⟨⟨((93468162059 : Rat) / 1099511627776), ((93468162065 : Rat) / 1099511627776)⟩, ⟨((496415599019 : Rat) / 2199023255552), ((496415599027 : Rat) / 2199023255552)⟩, ⟨((542965977013 : Rat) / 1099511627776), ((542965977015 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G002082P05AtU_exact : edge q11EdgeS005G002082P05U q11EdgeS005G002082Y = q11EdgeS005G002082P05 := by
  refine q11Edge082_exact q11EdgeS005G002082P05U q11EdgeS005G002082Y q11EdgeS005G002082P05LogArgument q11EdgeS005G002082P05AtanArgument q11EdgeS005G002082P05LogValue q11EdgeS005G002082P05AtanValue q11EdgeS005G002082P05
    q11EdgeS005G002082P05LogArgument_exact q11EdgeS005G002082P05AtanArgument_exact q11EdgeS005G002082P05LogValue_exact q11EdgeS005G002082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P05U = N3.frac (146550321502482333677) (246701549451343802500) := by simp only [q11EdgeS005G002082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 246701549451343802500 ≤ (146550321502482333677 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082P05LogValue.lo = N3.frac (496415599019) (1099511627776) := by simp only [q11EdgeS005G002082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082P05LogValue.hi = N3.frac (496415599027) (1099511627776) := by simp only [q11EdgeS005G002082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (496415599019 : Int) * (2199023255552 : Int) = (496415599019 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.lo) = N3.frac (496415599019) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (496415599027 : Int) * (2199023255552 : Int) = (496415599027 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.hi) = N3.frac (496415599027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082P05AtanValue.lo = N3.frac (542965977013) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082P05AtanValue.hi = N3.frac (542965977015) (1099511627776) := by simp only [q11EdgeS005G002082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((496415599019 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1702607656533 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1702607656533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (146550321502482333677 : Int) * (-1702607656533 : Int) * (542502444424216767994768916480000 : Int) = (-249517699457499165684029914961841 : Int) * 246701549451343802500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.lo) - (1 : Rat))) = N3.frac (-249517699457499165684029914961841) (542502444424216767994768916480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (542965977013 : Int) * (3390640277651354799967305728 : Int) = (1847719876665374830242421875 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082P05AtanValue.lo) = N3.frac (1847719876665374830242421875) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-249517699457499165684029914961841 : Int) * 3390640277651354799967305728 + (1847719876665374830242421875 : Int) * 542502444424216767994768916480000) * (542502444424216767994768916480000 : Int) = (46117480808960807154757585038159 : Int) * 542502444424216767994768916480000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P05AtanValue.lo)) = N3.frac (46117480808960807154757585038159) (542502444424216767994768916480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((496415599027 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1702607656525 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1702607656525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (246701549451343802500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (21700097776968670719790756659200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (146550321502482333677 : Int) * (-1702607656525 : Int) * (21700097776968670719790756659200 : Int) = (-9980707978253070524480402251697 : Int) * 246701549451343802500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.hi) - (1 : Rat))) = N3.frac (-9980707978253070524480402251697) (21700097776968670719790756659200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (542965977015 : Int) * (3390640277651354799967305728 : Int) = (1847719876672180854762890625 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082P05AtanValue.hi) = N3.frac (1847719876672180854762890625) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21700097776968670719790756659200 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (21700097776968670719790756659200 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-9980707978253070524480402251697 : Int) * 3390640277651354799967305728 + (1847719876672180854762890625 : Int) * 21700097776968670719790756659200) * (21700097776968670719790756659200 : Int) = (1844699232448886946002097748303 : Int) * 21700097776968670719790756659200 * 3390640277651354799967305728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P05AtanValue.hi)) = N3.frac (1844699232448886946002097748303) (21700097776968670719790756659200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (542502444424216767994768916480000 : Nat) := by decide +kernel
  have hInt79 : (93468162059 : Int) * 542502444424216767994768916480000 ≤ (46117480808960807154757585038159 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (46117480808960807154757585038159 : Int) * 1099511627776 < ((93468162059 : Int)+1) * 542502444424216767994768916480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P05AtanValue.lo))) = N3.frac (93468162059) 1099511627776 := root129_rdn_cert (93468162059 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21700097776968670719790756659200 : Nat) := by decide +kernel
  have hInt83 : ((93468162065 : Int)-1) * 21700097776968670719790756659200 < (1844699232448886946002097748303 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1844699232448886946002097748303 : Int) * 1099511627776 ≤ (93468162065 : Int) * 21700097776968670719790756659200 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P05AtanValue.hi))) = N3.frac (93468162065) 1099511627776 := root129_rup_cert (93468162065 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082P05.g.lo = N3.frac (93468162059) (1099511627776) := by simp only [q11EdgeS005G002082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (93468162059 : Int) * 1099511627776 = (93468162059 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P05AtanValue.lo))) = q11EdgeS005G002082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082P05.g.hi = N3.frac (93468162065) (1099511627776) := by simp only [q11EdgeS005G002082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (93468162065 : Int) * 1099511627776 = (93468162065 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P05AtanValue.hi))) = q11EdgeS005G002082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082P05.l.lo = N3.frac (496415599019) (2199023255552) := by simp only [q11EdgeS005G002082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (496415599019 : Int) * 2199023255552 = (496415599019 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.lo) = q11EdgeS005G002082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082P05.l.hi = N3.frac (496415599027) (2199023255552) := by simp only [q11EdgeS005G002082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (496415599027 : Int) * 2199023255552 = (496415599027 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P05LogValue.hi) = q11EdgeS005G002082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082P05.a.lo = N3.frac (542965977013) (1099511627776) := by simp only [q11EdgeS005G002082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (542965977013 : Int) * 1099511627776 = (542965977013 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082P05AtanValue.lo = q11EdgeS005G002082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082P05.a.hi = N3.frac (542965977015) (1099511627776) := by simp only [q11EdgeS005G002082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (542965977015 : Int) * 1099511627776 = (542965977015 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082P05AtanValue.hi = q11EdgeS005G002082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082P05_exact : edge (q11EdgeS005G002082X - pinnedEdge 5) q11EdgeS005G002082Y = q11EdgeS005G002082P05 := by
  rw [q11EdgeS005G002082P05U_exact]
  exact q11EdgeS005G002082P05AtU_exact

end Li2Lean.P0.Q11Data
end
