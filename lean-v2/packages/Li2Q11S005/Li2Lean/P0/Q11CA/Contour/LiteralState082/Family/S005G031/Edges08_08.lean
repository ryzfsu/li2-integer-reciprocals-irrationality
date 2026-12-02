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

def q11EdgeS005G031082P08U : Rat := ((-587613401845392432889 : Rat) / 455325664616049445000)
def q11EdgeS005G031082P08LogArgument : Rat := ((389925242248783883275009097188982368886321 : Rat) / 207321460858047141582429878684808025000000)
def q11EdgeS005G031082P08AtanArgument : Rat := ((-587613401845392432889 : Rat) / 211271702365625000000)
theorem q11EdgeS005G031082P08U_exact : q11EdgeS005G031082X - pinnedEdge 8 = q11EdgeS005G031082P08U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 32 - (40 : Int) * 455325664616049445000) * (455325664616049445000 : Int) = (-587613401845392432889 : Int) * 455325664616049445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X - pinnedEdge 8) = N3.frac (-587613401845392432889) (455325664616049445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082P08U = N3.frac (-587613401845392432889) (455325664616049445000) := by simp only [q11EdgeS005G031082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-587613401845392432889 : Int) * 455325664616049445000 = (-587613401845392432889 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X - pinnedEdge 8) = q11EdgeS005G031082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082P08LogArgument_exact : q11EdgeS005G031082P08U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082P08LogArgument := by
  have hBridge1 : q11EdgeS005G031082P08U = N3.frac (-587613401845392432889) (455325664616049445000) := by simp only [q11EdgeS005G031082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-587613401845392432889 : Int) * (-587613401845392432889 : Int) * (207321460858047141582429878684808025000000 : Int) = (345289510028314647053827456563982368886321 : Int) * 455325664616049445000 * 455325664616049445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P08U * q11EdgeS005G031082P08U) = N3.frac (345289510028314647053827456563982368886321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08U ^ 2) = (q11EdgeS005G031082P08U * q11EdgeS005G031082P08U) := pow_two q11EdgeS005G031082P08U
  have hBridge8 : (q11EdgeS005G031082P08U ^ 2) = N3.frac (345289510028314647053827456563982368886321) (207321460858047141582429878684808025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((345289510028314647053827456563982368886321 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 207321460858047141582429878684808025000000) * (207321460858047141582429878684808025000000 : Int) = (389925242248783883275009097188982368886321 : Int) * 207321460858047141582429878684808025000000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082P08U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (389925242248783883275009097188982368886321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082P08LogArgument = N3.frac (389925242248783883275009097188982368886321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (389925242248783883275009097188982368886321 : Int) * 207321460858047141582429878684808025000000 = (389925242248783883275009097188982368886321 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082P08U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082P08AtanArgument_exact : q11EdgeS005G031082P08U / q11EdgeS005G031082Y = q11EdgeS005G031082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G031082P08U = N3.frac (-587613401845392432889) (455325664616049445000) := by simp only [q11EdgeS005G031082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-587613401845392432889 : Int) * 91065132923209889 * (211271702365625000000 : Int) = (-587613401845392432889 : Int) * 455325664616049445000 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P08U / q11EdgeS005G031082Y) = N3.frac (-587613401845392432889) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082P08AtanArgument = N3.frac (-587613401845392432889) (211271702365625000000) := by simp only [q11EdgeS005G031082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-587613401845392432889 : Int) * 211271702365625000000 = (-587613401845392432889 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P08U / q11EdgeS005G031082Y) = q11EdgeS005G031082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082P08LogK : Int := 1
def q11EdgeS005G031082P08LogDown : Rat := ((1033967578757 : Rat) / 1099511627776)
def q11EdgeS005G031082P08LogUp : Rat := ((516983789379 : Rat) / 549755813888)
def q11EdgeS005G031082P08LogY : Rat := ((-65544049019 : Rat) / 2133479206533)
theorem q11EdgeS005G031082P08LogK_exact : logRed q11EdgeS005G031082P08LogArgument = q11EdgeS005G031082P08LogK := by
  have hBridge1 : q11EdgeS005G031082P08LogArgument = N3.frac (389925242248783883275009097188982368886321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207321460858047141582429878684808025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (34033070064868484983917191632947595848081 : Int) * 389925242248783883275009097188982368886321 + (-64008583745220088247063491186570847480939 : Int) * 207321460858047141582429878684808025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082P08LogArgument.num = (389925242248783883275009097188982368886321 : Int) ∧ q11EdgeS005G031082P08LogArgument.den = (207321460858047141582429878684808025000000 : Nat) := N3.canonical hInt2 (34033070064868484983917191632947595848081) (-64008583745220088247063491186570847480939) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 389925242248783883275009097188982368886321 := by decide +kernel
  have hInt6 : (389925242248783883275009097188982368886321 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 389925242248783883275009097188982368886321 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 207321460858047141582429878684808025000000 := by decide +kernel
  have hInt9 : (207321460858047141582429878684808025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 207321460858047141582429878684808025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (414642921716094283164859757369616050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (389925242248783883275009097188982368886321 : Int) * 1 * (414642921716094283164859757369616050000000 : Int) = (389925242248783883275009097188982368886321 : Int) * 207321460858047141582429878684808025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P08LogArgument / pow2z (1 : Int)) = N3.frac (389925242248783883275009097188982368886321) (414642921716094283164859757369616050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (414642921716094283164859757369616050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (389925242248783883275009097188982368886321 : Int) * 3 ≤ (4 : Int) * 414642921716094283164859757369616050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G031082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (414642921716094283164859757369616050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 414642921716094283164859757369616050000000 ≤ (389925242248783883275009097188982368886321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G031082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 389925242248783883275009097188982368886321 : Int) - (Nat.log2 207321460858047141582429878684808025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G031082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G031082P08LogDown_exact : rdn (q11EdgeS005G031082P08LogArgument / pow2z q11EdgeS005G031082P08LogK) = q11EdgeS005G031082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G031082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G031082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P08LogArgument = N3.frac (389925242248783883275009097188982368886321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (414642921716094283164859757369616050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (389925242248783883275009097188982368886321 : Int) * 1 * (414642921716094283164859757369616050000000 : Int) = (389925242248783883275009097188982368886321 : Int) * 207321460858047141582429878684808025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P08LogArgument / pow2z q11EdgeS005G031082P08LogK) = N3.frac (389925242248783883275009097188982368886321) (414642921716094283164859757369616050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (414642921716094283164859757369616050000000 : Nat) := by decide +kernel
  have hInt17 : (1033967578757 : Int) * 414642921716094283164859757369616050000000 ≤ (389925242248783883275009097188982368886321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (389925242248783883275009097188982368886321 : Int) * 1099511627776 < ((1033967578757 : Int)+1) * 414642921716094283164859757369616050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G031082P08LogArgument / pow2z q11EdgeS005G031082P08LogK)) = N3.frac (1033967578757) 1099511627776 := root129_rdn_cert (1033967578757 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082P08LogDown = N3.frac (1033967578757) (1099511627776) := by simp only [q11EdgeS005G031082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1033967578757 : Int) * 1099511627776 = (1033967578757 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G031082P08LogArgument / pow2z q11EdgeS005G031082P08LogK)) = q11EdgeS005G031082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082P08LogUp_exact : rup (q11EdgeS005G031082P08LogArgument / pow2z q11EdgeS005G031082P08LogK) = q11EdgeS005G031082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G031082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G031082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P08LogArgument = N3.frac (389925242248783883275009097188982368886321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (414642921716094283164859757369616050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (389925242248783883275009097188982368886321 : Int) * 1 * (414642921716094283164859757369616050000000 : Int) = (389925242248783883275009097188982368886321 : Int) * 207321460858047141582429878684808025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P08LogArgument / pow2z q11EdgeS005G031082P08LogK) = N3.frac (389925242248783883275009097188982368886321) (414642921716094283164859757369616050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (414642921716094283164859757369616050000000 : Nat) := by decide +kernel
  have hInt17 : ((1033967578758 : Int)-1) * 414642921716094283164859757369616050000000 < (389925242248783883275009097188982368886321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (389925242248783883275009097188982368886321 : Int) * 1099511627776 ≤ (1033967578758 : Int) * 414642921716094283164859757369616050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G031082P08LogArgument / pow2z q11EdgeS005G031082P08LogK)) = N3.frac (1033967578758) 1099511627776 := root129_rup_cert (1033967578758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082P08LogUp = N3.frac (516983789379) (549755813888) := by simp only [q11EdgeS005G031082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1033967578758 : Int) * 549755813888 = (516983789379 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G031082P08LogArgument / pow2z q11EdgeS005G031082P08LogK)) = q11EdgeS005G031082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082P08LogY_exact : logCoordinate q11EdgeS005G031082P08LogDown = q11EdgeS005G031082P08LogY := by
  have hBridge1 : q11EdgeS005G031082P08LogDown = N3.frac (1033967578757) (1099511627776) := by simp only [q11EdgeS005G031082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1033967578757 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-65544049019 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082P08LogDown - (1 : Rat)) = N3.frac (-65544049019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1033967578757 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2133479206533 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P08LogDown + (1 : Rat)) = N3.frac (2133479206533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-65544049019 : Int) * 1099511627776 * (2133479206533 : Int) = (-65544049019 : Int) * 1099511627776 * (2133479206533 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082P08LogDown - (1 : Rat)) / (q11EdgeS005G031082P08LogDown + (1 : Rat))) = N3.frac (-65544049019) (2133479206533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082P08LogDown = ((q11EdgeS005G031082P08LogDown - (1 : Rat)) / (q11EdgeS005G031082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082P08LogDown = N3.frac (-65544049019) (2133479206533) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-65544049019 : Int) * 2133479206533 = (-65544049019 : Int) * 2133479206533 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082P08LogDown = q11EdgeS005G031082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082P08LogH0 : Rat := ((250818928062392747167264000010233637142821404193321508019700246494409738565798046428197451030817700361428592348586883809796836 : Rat) / 250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955)
def q11EdgeS005G031082P08LogH1 : Rat := ((18372640185772103694177998380963131081631103765612502824704417475931679809623805853794197135848603321 : Rat) / 55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595)
def q11EdgeS005G031082P08LogH2 : Rat := ((2422104388905857516928606805572659276737962199451947280158504411526022212896 : Rat) / 12102357050216352732523482391407060072297642743351249653647683465986423604355)
def q11EdgeS005G031082P08LogH3 : Rat := ((76022828796488663423984091376867860845672310570605 : Rat) / 531769137385560355241378762712702899183193925296639)
def q11EdgeS005G031082P08LogH4 : Rat := ((1855841961964878431201564 : Rat) / 16689689590598490656226993)
def q11EdgeS005G031082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P08LogP1 : Rat := ((4296022361805074862361 : Rat) / 4551733524708679269880089)
def q11EdgeS005G031082P08LogP2 : Rat := ((18455808133129253543611852042647583094494321 : Rat) / 20718278079956896957456315430365048020124438647921)
def q11EdgeS005G031082P08LogP3 : Rat := ((79286564445107245319135063240683525910595978665341206935971151881 : Rat) / 94304080910776774539144018634340727836085527870269477820631299734959144969)
def q11EdgeS005G031082P08LogP4 : Rat := ((340616853846879902891838084726312074794305531421017995407140028386781804681462701251041 : Rat) / 429247046598422444756973602949272404268958159654025245643256322360060152006145561309936406597622241)
def q11EdgeS005G031082P08LogP5 : Rat := ((1463297620933886999633458667565592830311974588420839276747825884402696778249640241037602580185638095582967801 : Rat) / 1953818172384228090895909340024592420493204320635790901112607768772996342265592202247521995234148989019497613036116589459449)
def q11EdgeS005G031082P08LogP6 : Rat := ((6286359301508144383839065068141686227482273540722478581758764162600445199654607121149517781859911550746256059469414125445969838161 : Rat) / 8893259676426332446077134369555493807262613274150542615023683288568254535646736072071145275243701003258532749533524847765979661844514235563558010961)
theorem q11EdgeS005G031082P08LogH6_exact : hsum (q11EdgeS005G031082P08LogY ^ 2) 6 0 = q11EdgeS005G031082P08LogH6 := by
  have hBridge1 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge8 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082P08LogH5_exact : hsum (q11EdgeS005G031082P08LogY ^ 2) 5 1 = q11EdgeS005G031082P08LogH5 := by
  have hBridge1 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge8 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4296022361805074862361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4551733524708679269880089 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH6)) = q11EdgeS005G031082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P08LogY ^ 2) 5 0 q11EdgeS005G031082P08LogH6 q11EdgeS005G031082P08LogH5 q11EdgeS005G031082P08LogH6_exact hBridge32
theorem q11EdgeS005G031082P08LogH4_exact : hsum (q11EdgeS005G031082P08LogY ^ 2) 4 2 = q11EdgeS005G031082P08LogH4 := by
  have hBridge1 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge8 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P08LogH4 = N3.frac (1855841961964878431201564) (16689689590598490656226993) := by simp only [q11EdgeS005G031082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50069068771795471968680979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4296022361805074862361 : Int) * (1 : Int) * (50069068771795471968680979 : Int) = (4296022361805074862361 : Int) * 4551733524708679269880089 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH5) = N3.frac (4296022361805074862361) (50069068771795471968680979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50069068771795471968680979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16689689590598490656226993 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50069068771795471968680979 + (4296022361805074862361 : Int) * 9) * (16689689590598490656226993 : Int) = (1855841961964878431201564 : Int) * 9 * 50069068771795471968680979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH5)) = N3.frac (1855841961964878431201564) (16689689590598490656226993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16689689590598490656226993 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16689689590598490656226993 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1855841961964878431201564 : Int) * 16689689590598490656226993 = (1855841961964878431201564 : Int) * 16689689590598490656226993 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH5)) = q11EdgeS005G031082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P08LogY ^ 2) 4 1 q11EdgeS005G031082P08LogH5 q11EdgeS005G031082P08LogH4 q11EdgeS005G031082P08LogH5_exact hBridge32
theorem q11EdgeS005G031082P08LogH3_exact : hsum (q11EdgeS005G031082P08LogY ^ 2) 3 3 = q11EdgeS005G031082P08LogH3 := by
  have hBridge1 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge8 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P08LogH3 = N3.frac (76022828796488663423984091376867860845672310570605) (531769137385560355241378762712702899183193925296639) := by simp only [q11EdgeS005G031082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P08LogH4 = N3.frac (1855841961964878431201564) (16689689590598490656226993) := by simp only [q11EdgeS005G031082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16689689590598490656226993 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (75967019626508622177339823244671842740456275042377 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4296022361805074862361 : Int) * (1855841961964878431201564 : Int) * (75967019626508622177339823244671842740456275042377 : Int) = (7972738568577320949181161742288300745147932604 : Int) * 4551733524708679269880089 * 16689689590598490656226993 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH4) = N3.frac (7972738568577320949181161742288300745147932604) (75967019626508622177339823244671842740456275042377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (75967019626508622177339823244671842740456275042377 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (531769137385560355241378762712702899183193925296639 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 75967019626508622177339823244671842740456275042377 + (7972738568577320949181161742288300745147932604 : Int) * 7) * (531769137385560355241378762712702899183193925296639 : Int) = (76022828796488663423984091376867860845672310570605 : Int) * 7 * 75967019626508622177339823244671842740456275042377 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH4)) = N3.frac (76022828796488663423984091376867860845672310570605) (531769137385560355241378762712702899183193925296639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (531769137385560355241378762712702899183193925296639 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (531769137385560355241378762712702899183193925296639 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (76022828796488663423984091376867860845672310570605 : Int) * 531769137385560355241378762712702899183193925296639 = (76022828796488663423984091376867860845672310570605 : Int) * 531769137385560355241378762712702899183193925296639 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH4)) = q11EdgeS005G031082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P08LogY ^ 2) 3 2 q11EdgeS005G031082P08LogH4 q11EdgeS005G031082P08LogH3 q11EdgeS005G031082P08LogH4_exact hBridge32
theorem q11EdgeS005G031082P08LogH2_exact : hsum (q11EdgeS005G031082P08LogY ^ 2) 2 4 = q11EdgeS005G031082P08LogH2 := by
  have hBridge1 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge8 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P08LogH2 = N3.frac (2422104388905857516928606805572659276737962199451947280158504411526022212896) (12102357050216352732523482391407060072297642743351249653647683465986423604355) := by simp only [q11EdgeS005G031082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P08LogH3 = N3.frac (76022828796488663423984091376867860845672310570605) (531769137385560355241378762712702899183193925296639) := by simp only [q11EdgeS005G031082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (531769137385560355241378762712702899183193925296639 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2420471410043270546504696478281412014459528548670249930729536693197284720871 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4296022361805074862361 : Int) * (76022828796488663423984091376867860845672310570605 : Int) * (2420471410043270546504696478281412014459528548670249930729536693197284720871 : Int) = (326595772517394084782065458249452455686730156339469885793543665747498405 : Int) * 4551733524708679269880089 * 531769137385560355241378762712702899183193925296639 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH3) = N3.frac (326595772517394084782065458249452455686730156339469885793543665747498405) (2420471410043270546504696478281412014459528548670249930729536693197284720871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2420471410043270546504696478281412014459528548670249930729536693197284720871 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12102357050216352732523482391407060072297642743351249653647683465986423604355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2420471410043270546504696478281412014459528548670249930729536693197284720871 + (326595772517394084782065458249452455686730156339469885793543665747498405 : Int) * 5) * (12102357050216352732523482391407060072297642743351249653647683465986423604355 : Int) = (2422104388905857516928606805572659276737962199451947280158504411526022212896 : Int) * 5 * 2420471410043270546504696478281412014459528548670249930729536693197284720871 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH3)) = N3.frac (2422104388905857516928606805572659276737962199451947280158504411526022212896) (12102357050216352732523482391407060072297642743351249653647683465986423604355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12102357050216352732523482391407060072297642743351249653647683465986423604355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12102357050216352732523482391407060072297642743351249653647683465986423604355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2422104388905857516928606805572659276737962199451947280158504411526022212896 : Int) * 12102357050216352732523482391407060072297642743351249653647683465986423604355 = (2422104388905857516928606805572659276737962199451947280158504411526022212896 : Int) * 12102357050216352732523482391407060072297642743351249653647683465986423604355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH3)) = q11EdgeS005G031082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P08LogY ^ 2) 2 3 q11EdgeS005G031082P08LogH3 q11EdgeS005G031082P08LogH2 q11EdgeS005G031082P08LogH3_exact hBridge32
theorem q11EdgeS005G031082P08LogH1_exact : hsum (q11EdgeS005G031082P08LogY ^ 2) 1 5 = q11EdgeS005G031082P08LogH1 := by
  have hBridge1 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge8 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P08LogH1 = N3.frac (18372640185772103694177998380963131081631103765612502824704417475931679809623805853794197135848603321) (55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595) := by simp only [q11EdgeS005G031082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P08LogH2 = N3.frac (2422104388905857516928606805572659276737962199451947280158504411526022212896) (12102357050216352732523482391407060072297642743351249653647683465986423604355) := by simp only [q11EdgeS005G031082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12102357050216352732523482391407060072297642743351249653647683465986423604355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4296022361805074862361 : Int) * (2422104388905857516928606805572659276737962199451947280158504411526022212896 : Int) * (55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 : Int) = (10405414617365779574127588133144899014560269301422872187341463862439973805356842202473075839207456 : Int) * 4551733524708679269880089 * 12102357050216352732523482391407060072297642743351249653647683465986423604355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH2) = N3.frac (10405414617365779574127588133144899014560269301422872187341463862439973805356842202473075839207456) (55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 + (10405414617365779574127588133144899014560269301422872187341463862439973805356842202473075839207456 : Int) * 3) * (55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 : Int) = (18372640185772103694177998380963131081631103765612502824704417475931679809623805853794197135848603321 : Int) * 3 * 55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH2)) = N3.frac (18372640185772103694177998380963131081631103765612502824704417475931679809623805853794197135848603321) (55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18372640185772103694177998380963131081631103765612502824704417475931679809623805853794197135848603321 : Int) * 55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 = (18372640185772103694177998380963131081631103765612502824704417475931679809623805853794197135848603321 : Int) * 55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH2)) = q11EdgeS005G031082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P08LogY ^ 2) 1 4 q11EdgeS005G031082P08LogH2 q11EdgeS005G031082P08LogH1 q11EdgeS005G031082P08LogH2_exact hBridge32
theorem q11EdgeS005G031082P08LogH0_exact : hsum (q11EdgeS005G031082P08LogY ^ 2) 0 6 = q11EdgeS005G031082P08LogH0 := by
  have hBridge1 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge8 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P08LogH0 = N3.frac (250818928062392747167264000010233637142821404193321508019700246494409738565798046428197451030817700361428592348586883809796836) (250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955) := by simp only [q11EdgeS005G031082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P08LogH1 = N3.frac (18372640185772103694177998380963131081631103765612502824704417475931679809623805853794197135848603321) (55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595) := by simp only [q11EdgeS005G031082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4296022361805074862361 : Int) * (18372640185772103694177998380963131081631103765612502824704417475931679809623805853794197135848603321 : Int) * (250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 : Int) = (78929273083475502288968040410943179526849711728342376915582835208541308380380473098794975768580103926398675618588162500881 : Int) * 4551733524708679269880089 * 55086704313464213743811612378489958547849630488933239857551228036207719507455347034775172180028187595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH1) = N3.frac (78929273083475502288968040410943179526849711728342376915582835208541308380380473098794975768580103926398675618588162500881) (250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 + (78929273083475502288968040410943179526849711728342376915582835208541308380380473098794975768580103926398675618588162500881 : Int) * 1) * (250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 : Int) = (250818928062392747167264000010233637142821404193321508019700246494409738565798046428197451030817700361428592348586883809796836 : Int) * 1 * 250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH1)) = N3.frac (250818928062392747167264000010233637142821404193321508019700246494409738565798046428197451030817700361428592348586883809796836) (250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (250818928062392747167264000010233637142821404193321508019700246494409738565798046428197451030817700361428592348586883809796836 : Int) * 250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 = (250818928062392747167264000010233637142821404193321508019700246494409738565798046428197451030817700361428592348586883809796836 : Int) * 250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P08LogY ^ 2) * q11EdgeS005G031082P08LogH1)) = q11EdgeS005G031082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P08LogY ^ 2) 0 5 q11EdgeS005G031082P08LogH1 q11EdgeS005G031082P08LogH0 q11EdgeS005G031082P08LogH1_exact hBridge32
theorem q11EdgeS005G031082P08LogP0_exact : (q11EdgeS005G031082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P08LogP0 := by
  have hBridge1 : q11EdgeS005G031082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082P08LogP1_exact : (q11EdgeS005G031082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P08LogP1 := by
  have hBridge1 : q11EdgeS005G031082P08LogP1 = N3.frac (4296022361805074862361) (4551733524708679269880089) := by simp only [q11EdgeS005G031082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge10 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4296022361805074862361 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 1 * 4551733524708679269880089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P08LogP0 * (q11EdgeS005G031082P08LogY ^ 2)) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4296022361805074862361 : Int) * 4551733524708679269880089 = (4296022361805074862361 : Int) * 4551733524708679269880089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P08LogP0 * (q11EdgeS005G031082P08LogY ^ 2)) = q11EdgeS005G031082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P08LogY ^ 2) 0 q11EdgeS005G031082P08LogP0 q11EdgeS005G031082P08LogP1 q11EdgeS005G031082P08LogP0_exact hBridge19
theorem q11EdgeS005G031082P08LogP2_exact : (q11EdgeS005G031082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P08LogP2 := by
  have hBridge1 : q11EdgeS005G031082P08LogP2 = N3.frac (18455808133129253543611852042647583094494321) (20718278079956896957456315430365048020124438647921) := by simp only [q11EdgeS005G031082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P08LogP1 = N3.frac (4296022361805074862361) (4551733524708679269880089) := by simp only [q11EdgeS005G031082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge10 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge9.trans hBridge8
  have hInt11 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20718278079956896957456315430365048020124438647921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4296022361805074862361 : Int) * (4296022361805074862361 : Int) * (20718278079956896957456315430365048020124438647921 : Int) = (18455808133129253543611852042647583094494321 : Int) * 4551733524708679269880089 * 4551733524708679269880089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P08LogP1 * (q11EdgeS005G031082P08LogY ^ 2)) = N3.frac (18455808133129253543611852042647583094494321) (20718278079956896957456315430365048020124438647921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20718278079956896957456315430365048020124438647921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20718278079956896957456315430365048020124438647921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18455808133129253543611852042647583094494321 : Int) * 20718278079956896957456315430365048020124438647921 = (18455808133129253543611852042647583094494321 : Int) * 20718278079956896957456315430365048020124438647921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P08LogP1 * (q11EdgeS005G031082P08LogY ^ 2)) = q11EdgeS005G031082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P08LogY ^ 2) 1 q11EdgeS005G031082P08LogP1 q11EdgeS005G031082P08LogP2 q11EdgeS005G031082P08LogP1_exact hBridge19
theorem q11EdgeS005G031082P08LogP3_exact : (q11EdgeS005G031082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P08LogP3 := by
  have hBridge1 : q11EdgeS005G031082P08LogP3 = N3.frac (79286564445107245319135063240683525910595978665341206935971151881) (94304080910776774539144018634340727836085527870269477820631299734959144969) := by simp only [q11EdgeS005G031082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P08LogP2 = N3.frac (18455808133129253543611852042647583094494321) (20718278079956896957456315430365048020124438647921) := by simp only [q11EdgeS005G031082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge10 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge9.trans hBridge8
  have hInt11 : (20718278079956896957456315430365048020124438647921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (94304080910776774539144018634340727836085527870269477820631299734959144969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18455808133129253543611852042647583094494321 : Int) * (4296022361805074862361 : Int) * (94304080910776774539144018634340727836085527870269477820631299734959144969 : Int) = (79286564445107245319135063240683525910595978665341206935971151881 : Int) * 20718278079956896957456315430365048020124438647921 * 4551733524708679269880089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P08LogP2 * (q11EdgeS005G031082P08LogY ^ 2)) = N3.frac (79286564445107245319135063240683525910595978665341206935971151881) (94304080910776774539144018634340727836085527870269477820631299734959144969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94304080910776774539144018634340727836085527870269477820631299734959144969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (94304080910776774539144018634340727836085527870269477820631299734959144969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (79286564445107245319135063240683525910595978665341206935971151881 : Int) * 94304080910776774539144018634340727836085527870269477820631299734959144969 = (79286564445107245319135063240683525910595978665341206935971151881 : Int) * 94304080910776774539144018634340727836085527870269477820631299734959144969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P08LogP2 * (q11EdgeS005G031082P08LogY ^ 2)) = q11EdgeS005G031082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P08LogY ^ 2) 2 q11EdgeS005G031082P08LogP2 q11EdgeS005G031082P08LogP3 q11EdgeS005G031082P08LogP2_exact hBridge19
theorem q11EdgeS005G031082P08LogP4_exact : (q11EdgeS005G031082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P08LogP4 := by
  have hBridge1 : q11EdgeS005G031082P08LogP4 = N3.frac (340616853846879902891838084726312074794305531421017995407140028386781804681462701251041) (429247046598422444756973602949272404268958159654025245643256322360060152006145561309936406597622241) := by simp only [q11EdgeS005G031082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P08LogP3 = N3.frac (79286564445107245319135063240683525910595978665341206935971151881) (94304080910776774539144018634340727836085527870269477820631299734959144969) := by simp only [q11EdgeS005G031082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge10 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge9.trans hBridge8
  have hInt11 : (94304080910776774539144018634340727836085527870269477820631299734959144969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (429247046598422444756973602949272404268958159654025245643256322360060152006145561309936406597622241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (79286564445107245319135063240683525910595978665341206935971151881 : Int) * (4296022361805074862361 : Int) * (429247046598422444756973602949272404268958159654025245643256322360060152006145561309936406597622241 : Int) = (340616853846879902891838084726312074794305531421017995407140028386781804681462701251041 : Int) * 94304080910776774539144018634340727836085527870269477820631299734959144969 * 4551733524708679269880089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P08LogP3 * (q11EdgeS005G031082P08LogY ^ 2)) = N3.frac (340616853846879902891838084726312074794305531421017995407140028386781804681462701251041) (429247046598422444756973602949272404268958159654025245643256322360060152006145561309936406597622241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429247046598422444756973602949272404268958159654025245643256322360060152006145561309936406597622241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (429247046598422444756973602949272404268958159654025245643256322360060152006145561309936406597622241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (340616853846879902891838084726312074794305531421017995407140028386781804681462701251041 : Int) * 429247046598422444756973602949272404268958159654025245643256322360060152006145561309936406597622241 = (340616853846879902891838084726312074794305531421017995407140028386781804681462701251041 : Int) * 429247046598422444756973602949272404268958159654025245643256322360060152006145561309936406597622241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P08LogP3 * (q11EdgeS005G031082P08LogY ^ 2)) = q11EdgeS005G031082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P08LogY ^ 2) 3 q11EdgeS005G031082P08LogP3 q11EdgeS005G031082P08LogP4 q11EdgeS005G031082P08LogP3_exact hBridge19
theorem q11EdgeS005G031082P08LogP5_exact : (q11EdgeS005G031082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P08LogP5 := by
  have hBridge1 : q11EdgeS005G031082P08LogP5 = N3.frac (1463297620933886999633458667565592830311974588420839276747825884402696778249640241037602580185638095582967801) (1953818172384228090895909340024592420493204320635790901112607768772996342265592202247521995234148989019497613036116589459449) := by simp only [q11EdgeS005G031082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P08LogP4 = N3.frac (340616853846879902891838084726312074794305531421017995407140028386781804681462701251041) (429247046598422444756973602949272404268958159654025245643256322360060152006145561309936406597622241) := by simp only [q11EdgeS005G031082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge10 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge9.trans hBridge8
  have hInt11 : (429247046598422444756973602949272404268958159654025245643256322360060152006145561309936406597622241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1953818172384228090895909340024592420493204320635790901112607768772996342265592202247521995234148989019497613036116589459449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (340616853846879902891838084726312074794305531421017995407140028386781804681462701251041 : Int) * (4296022361805074862361 : Int) * (1953818172384228090895909340024592420493204320635790901112607768772996342265592202247521995234148989019497613036116589459449 : Int) = (1463297620933886999633458667565592830311974588420839276747825884402696778249640241037602580185638095582967801 : Int) * 429247046598422444756973602949272404268958159654025245643256322360060152006145561309936406597622241 * 4551733524708679269880089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P08LogP4 * (q11EdgeS005G031082P08LogY ^ 2)) = N3.frac (1463297620933886999633458667565592830311974588420839276747825884402696778249640241037602580185638095582967801) (1953818172384228090895909340024592420493204320635790901112607768772996342265592202247521995234148989019497613036116589459449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1953818172384228090895909340024592420493204320635790901112607768772996342265592202247521995234148989019497613036116589459449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1953818172384228090895909340024592420493204320635790901112607768772996342265592202247521995234148989019497613036116589459449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1463297620933886999633458667565592830311974588420839276747825884402696778249640241037602580185638095582967801 : Int) * 1953818172384228090895909340024592420493204320635790901112607768772996342265592202247521995234148989019497613036116589459449 = (1463297620933886999633458667565592830311974588420839276747825884402696778249640241037602580185638095582967801 : Int) * 1953818172384228090895909340024592420493204320635790901112607768772996342265592202247521995234148989019497613036116589459449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P08LogP4 * (q11EdgeS005G031082P08LogY ^ 2)) = q11EdgeS005G031082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P08LogY ^ 2) 4 q11EdgeS005G031082P08LogP4 q11EdgeS005G031082P08LogP5 q11EdgeS005G031082P08LogP4_exact hBridge19
theorem q11EdgeS005G031082P08LogP6_exact : (q11EdgeS005G031082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P08LogP6 := by
  have hBridge1 : q11EdgeS005G031082P08LogP6 = N3.frac (6286359301508144383839065068141686227482273540722478581758764162600445199654607121149517781859911550746256059469414125445969838161) (8893259676426332446077134369555493807262613274150542615023683288568254535646736072071145275243701003258532749533524847765979661844514235563558010961) := by simp only [q11EdgeS005G031082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P08LogP5 = N3.frac (1463297620933886999633458667565592830311974588420839276747825884402696778249640241037602580185638095582967801) (1953818172384228090895909340024592420493204320635790901112607768772996342265592202247521995234148989019497613036116589459449) := by simp only [q11EdgeS005G031082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge10 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge9.trans hBridge8
  have hInt11 : (1953818172384228090895909340024592420493204320635790901112607768772996342265592202247521995234148989019497613036116589459449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8893259676426332446077134369555493807262613274150542615023683288568254535646736072071145275243701003258532749533524847765979661844514235563558010961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1463297620933886999633458667565592830311974588420839276747825884402696778249640241037602580185638095582967801 : Int) * (4296022361805074862361 : Int) * (8893259676426332446077134369555493807262613274150542615023683288568254535646736072071145275243701003258532749533524847765979661844514235563558010961 : Int) = (6286359301508144383839065068141686227482273540722478581758764162600445199654607121149517781859911550746256059469414125445969838161 : Int) * 1953818172384228090895909340024592420493204320635790901112607768772996342265592202247521995234148989019497613036116589459449 * 4551733524708679269880089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P08LogP5 * (q11EdgeS005G031082P08LogY ^ 2)) = N3.frac (6286359301508144383839065068141686227482273540722478581758764162600445199654607121149517781859911550746256059469414125445969838161) (8893259676426332446077134369555493807262613274150542615023683288568254535646736072071145275243701003258532749533524847765979661844514235563558010961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8893259676426332446077134369555493807262613274150542615023683288568254535646736072071145275243701003258532749533524847765979661844514235563558010961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8893259676426332446077134369555493807262613274150542615023683288568254535646736072071145275243701003258532749533524847765979661844514235563558010961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6286359301508144383839065068141686227482273540722478581758764162600445199654607121149517781859911550746256059469414125445969838161 : Int) * 8893259676426332446077134369555493807262613274150542615023683288568254535646736072071145275243701003258532749533524847765979661844514235563558010961 = (6286359301508144383839065068141686227482273540722478581758764162600445199654607121149517781859911550746256059469414125445969838161 : Int) * 8893259676426332446077134369555493807262613274150542615023683288568254535646736072071145275243701003258532749533524847765979661844514235563558010961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P08LogP5 * (q11EdgeS005G031082P08LogY ^ 2)) = q11EdgeS005G031082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P08LogY ^ 2) 5 q11EdgeS005G031082P08LogP5 q11EdgeS005G031082P08LogP6 q11EdgeS005G031082P08LogP5_exact hBridge19
def q11EdgeS005G031082P08LogPositive : QI := ⟨((86818055851 : Rat) / 137438953472), ((347272223405 : Rat) / 549755813888)⟩
theorem q11EdgeS005G031082P08LogPositive_exact : logPos q11EdgeS005G031082P08LogArgument q11EdgeS005G031082P08LogK = q11EdgeS005G031082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082P08LogArgument q11EdgeS005G031082P08LogK q11EdgeS005G031082P08LogDown q11EdgeS005G031082P08LogUp q11EdgeS005G031082P08LogY q11EdgeS005G031082P08LogH0 q11EdgeS005G031082P08LogP6 q11EdgeS005G031082P08LogPositive
    q11EdgeS005G031082P08LogDown_exact q11EdgeS005G031082P08LogUp_exact q11EdgeS005G031082P08LogY_exact q11EdgeS005G031082P08LogH0_exact q11EdgeS005G031082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P08LogDown = N3.frac (1033967578757) (1099511627776) := by simp only [q11EdgeS005G031082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P08LogUp = N3.frac (516983789379) (549755813888) := by simp only [q11EdgeS005G031082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P08LogY = N3.frac (-65544049019) (2133479206533) := by simp only [q11EdgeS005G031082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082P08LogH0 = N3.frac (250818928062392747167264000010233637142821404193321508019700246494409738565798046428197451030817700361428592348586883809796836) (250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955) := by simp only [q11EdgeS005G031082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P08LogP6 = N3.frac (6286359301508144383839065068141686227482273540722478581758764162600445199654607121149517781859911550746256059469414125445969838161) (8893259676426332446077134369555493807262613274150542615023683288568254535646736072071145275243701003258532749533524847765979661844514235563558010961) := by simp only [q11EdgeS005G031082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1033967578757 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2133479206533 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-65544049019 : Int) * 1 < (0 : Int) * 2133479206533 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G031082P08LogY) = N3.frac (65544049019) (2133479206533) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-65544049019) (2133479206533))
  have hInt18 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-65544049019 : Int) * (250818928062392747167264000010233637142821404193321508019700246494409738565798046428197451030817700361428592348586883809796836 : Int) * (534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015 : Int) = (-16439688115814504910761225008784770014531745220409477074070234573915974814027641911944211594174767432142329673763947047809781291215103884 : Int) * 2133479206533 * 250739998789309271664975031969822693963294554481593165642784663659201197257417665955098656055049120257502193672968295647295955 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogH0) = N3.frac (-16439688115814504910761225008784770014531745220409477074070234573915974814027641911944211594174767432142329673763947047809781291215103884) (534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-16439688115814504910761225008784770014531745220409477074070234573915974814027641911944211594174767432142329673763947047809781291215103884 : Int) * (534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015 : Int) = (-32879376231629009821522450017569540029063490440818954148140469147831949628055283823888423188349534864284659347527894095619562582430207768 : Int) * 1 * 534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogH0)) = N3.frac (-32879376231629009821522450017569540029063490440818954148140469147831949628055283823888423188349534864284659347527894095619562582430207768) (534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8893259676426332446077134369555493807262613274150542615023683288568254535646736072071145275243701003258532749533524847765979661844514235563558010961 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18973584597953976072083917643273678119829635400890732857892130707497691756324376839033616123751503104638310497936579418094401906623449886508962795315389996808213 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65544049019 : Int) * (6286359301508144383839065068141686227482273540722478581758764162600445199654607121149517781859911550746256059469414125445969838161 : Int) * (18973584597953976072083917643273678119829635400890732857892130707497691756324376839033616123751503104638310497936579418094401906623449886508962795315389996808213 : Int) = (412033442209096416122077232233409257331415321906680828837974037506344066677384811017810465122438191673116913192589058569441662308420080814059 : Int) * 2133479206533 * 8893259676426332446077134369555493807262613274150542615023683288568254535646736072071145275243701003258532749533524847765979661844514235563558010961 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G031082P08LogY) * q11EdgeS005G031082P08LogP6) = N3.frac (412033442209096416122077232233409257331415321906680828837974037506344066677384811017810465122438191673116913192589058569441662308420080814059) (18973584597953976072083917643273678119829635400890732857892130707497691756324376839033616123751503104638310497936579418094401906623449886508962795315389996808213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2133479206533 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-65544049019 : Int) * (-65544049019 : Int) * (4551733524708679269880089 : Int) = (4296022361805074862361 : Int) * 2133479206533 * 2133479206533 := by decide +kernel
  have hBridge37 : (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) = N3.frac (4296022361805074862361) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G031082P08LogY ^ 2) = (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogY) := pow_two q11EdgeS005G031082P08LogY
  have hBridge39 : (q11EdgeS005G031082P08LogY ^ 2) = N3.frac (4296022361805074862361) (4551733524708679269880089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4551733524708679269880089 - (4296022361805074862361 : Int) * 1) * (4551733524708679269880089 : Int) = (4547437502346874195017728 : Int) * 1 * 4551733524708679269880089 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G031082P08LogY ^ 2)) = N3.frac (4547437502346874195017728) (4551733524708679269880089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18973584597953976072083917643273678119829635400890732857892130707497691756324376839033616123751503104638310497936579418094401906623449886508962795315389996808213 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4551733524708679269880089 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (18955676927552372870218235972140303461703594255997802713078541504687522980347866367465494040844800080459039197031092255568780072510308226185015321453428029259776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4547437502346874195017728 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (412033442209096416122077232233409257331415321906680828837974037506344066677384811017810465122438191673116913192589058569441662308420080814059 : Int) * 4551733524708679269880089 * (18955676927552372870218235972140303461703594255997802713078541504687522980347866367465494040844800080459039197031092255568780072510308226185015321453428029259776 : Int) = (412033442209096416122077232233409257331415321906680828837974037506344066677384811017810465122438191673116913192589058569441662308420080814059 : Int) * 18973584597953976072083917643273678119829635400890732857892130707497691756324376839033616123751503104638310497936579418094401906623449886508962795315389996808213 * (4547437502346874195017728 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G031082P08LogY) * q11EdgeS005G031082P08LogP6) / ((1 : Rat) - (q11EdgeS005G031082P08LogY ^ 2))) = N3.frac (412033442209096416122077232233409257331415321906680828837974037506344066677384811017810465122438191673116913192589058569441662308420080814059) (18955676927552372870218235972140303461703594255997802713078541504687522980347866367465494040844800080459039197031092255568780072510308226185015321453428029259776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (18955676927552372870218235972140303461703594255997802713078541504687522980347866367465494040844800080459039197031092255568780072510308226185015321453428029259776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (9477838463776186435109117986070151730851797127998901356539270752343761490173933183732747020422400040229519598515546127784390036255154113092507660726714014629888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (412033442209096416122077232233409257331415321906680828837974037506344066677384811017810465122438191673116913192589058569441662308420080814059 : Int) * (9477838463776186435109117986070151730851797127998901356539270752343761490173933183732747020422400040229519598515546127784390036255154113092507660726714014629888 : Int) = (412033442209096416122077232233409257331415321906680828837974037506344066677384811017810465122438191673116913192589058569441662308420080814059 : Int) * 1 * 18955676927552372870218235972140303461703594255997802713078541504687522980347866367465494040844800080459039197031092255568780072510308226185015321453428029259776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G031082P08LogY) * q11EdgeS005G031082P08LogP6) / ((1 : Rat) - (q11EdgeS005G031082P08LogY ^ 2)))) = N3.frac (412033442209096416122077232233409257331415321906680828837974037506344066677384811017810465122438191673116913192589058569441662308420080814059) (9477838463776186435109117986070151730851797127998901356539270752343761490173933183732747020422400040229519598515546127784390036255154113092507660726714014629888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G031082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G031082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G031082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G031082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((516983789379 : Int) * 1099511627776 - (1033967578757 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G031082P08LogUp - q11EdgeS005G031082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1033967578757 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1033967578757 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1033967578757 : Int) = (1 : Int) * 1099511627776 * (1033967578757 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P08LogUp - q11EdgeS005G031082P08LogDown) / q11EdgeS005G031082P08LogDown) = N3.frac (1) (1033967578757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (9477838463776186435109117986070151730851797127998901356539270752343761490173933183732747020422400040229519598515546127784390036255154113092507660726714014629888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-32879376231629009821522450017569540029063490440818954148140469147831949628055283823888423188349534864284659347527894095619562582430207768 : Int) * 9477838463776186435109117986070151730851797127998901356539270752343761490173933183732747020422400040229519598515546127784390036255154113092507660726714014629888 - (412033442209096416122077232233409257331415321906680828837974037506344066677384811017810465122438191673116913192589058569441662308420080814059 : Int) * 534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015) * (3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880 : Int) = (-224275362794223307623456147021209566954162144036280221085380309513279065303782494564296220468684752683375797928937852720552673715479822157357027895745335338379371 : Int) * 534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015 * 9477838463776186435109117986070151730851797127998901356539270752343761490173933183732747020422400040229519598515546127784390036255154113092507660726714014629888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P08LogY) * q11EdgeS005G031082P08LogP6) / ((1 : Rat) - (q11EdgeS005G031082P08LogY ^ 2))))) = N3.frac (-224275362794223307623456147021209566954162144036280221085380309513279065303782494564296220468684752683375797928937852720552673715479822157357027895745335338379371) (3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G031082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (347992688041098764182759325469685403478426160266835882403146671262011353847214152883253822599661256359898094694946790618609444042037423471509499490717401088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-224275362794223307623456147021209566954162144036280221085380309513279065303782494564296220468684752683375797928937852720552673715479822157357027895745335338379371 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880) * (347992688041098764182759325469685403478426160266835882403146671262011353847214152883253822599661256359898094694946790618609444042037423471509499490717401088000000000000000000000 : Int) = (219821585241209743096370199662138447446695168667359024801086619358350353795371798035257603089490226124400702993159881791049057266863827345676333586280633260294079144711066898821 : Int) * 3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P08LogY) * q11EdgeS005G031082P08LogP6) / ((1 : Rat) - (q11EdgeS005G031082P08LogY ^ 2))))) + ((q11EdgeS005G031082P08LogK : Rat) * L2.lo)) = N3.frac (219821585241209743096370199662138447446695168667359024801086619358350353795371798035257603089490226124400702993159881791049057266863827345676333586280633260294079144711066898821) (347992688041098764182759325469685403478426160266835882403146671262011353847214152883253822599661256359898094694946790618609444042037423471509499490717401088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9477838463776186435109117986070151730851797127998901356539270752343761490173933183732747020422400040229519598515546127784390036255154113092507660726714014629888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-32879376231629009821522450017569540029063490440818954148140469147831949628055283823888423188349534864284659347527894095619562582430207768 : Int) * 9477838463776186435109117986070151730851797127998901356539270752343761490173933183732747020422400040229519598515546127784390036255154113092507660726714014629888 + (412033442209096416122077232233409257331415321906680828837974037506344066677384811017810465122438191673116913192589058569441662308420080814059 : Int) * 534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015) * (3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880 : Int) = (-224275362794223307306190396520205326540162675216555092940190511645134827098542485684411289127098448199661739784660445132252650557186247058886947918261873111553941 : Int) * 534948573663100925554931071014233629117506155121949126189283861140213850649359057710460728326060873055315476797911292288458331700420474015 * 9477838463776186435109117986070151730851797127998901356539270752343761490173933183732747020422400040229519598515546127784390036255154113092507660726714014629888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P08LogY) * q11EdgeS005G031082P08LogP6) / ((1 : Rat) - (q11EdgeS005G031082P08LogY ^ 2))))) = N3.frac (-224275362794223307306190396520205326540162675216555092940190511645134827098542485684411289127098448199661739784660445132252650557186247058886947918261873111553941) (3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1033967578757 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-224275362794223307306190396520205326540162675216555092940190511645134827098542485684411289127098448199661739784660445132252650557186247058886947918261873111553941 : Int) * 1033967578757 + (1 : Int) * 3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880) * (3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880 : Int) = (-224275362790694214244161803270097279792196640803658198562215510984001385118242468390609982734172539005033481571369763421952988526100639840334075974054652150110101 : Int) * 3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880 * 1033967578757 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P08LogY) * q11EdgeS005G031082P08LogP6) / ((1 : Rat) - (q11EdgeS005G031082P08LogY ^ 2))))) + ((q11EdgeS005G031082P08LogUp - q11EdgeS005G031082P08LogDown) / q11EdgeS005G031082P08LogDown)) = N3.frac (-224275362790694214244161803270097279792196640803658198562215510984001385118242468390609982734172539005033481571369763421952988526100639840334075974054652150110101) (3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G031082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (347992688041098764182759325469685403478426160266835882403146671262011353847214152883253822599661256359898094694946790618609444042037423471509499490717401088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-224275362790694214244161803270097279792196640803658198562215510984001385118242468390609982734172539005033481571369763421952988526100639840334075974054652150110101 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880) * (347992688041098764182759325469685403478426160266835882403146671262011353847214152883253822599661256359898094694946790618609444042037423471509499490717401088000000000000000000000 : Int) = (219821585241546303668321427952664467395605167909880218395021893522889429380528014219238410003650876182582410753058135547962056442394038563196088194973652890898812177832155393659 : Int) * 3648967808553831777517010424637008416377941894279577022267619239652348173716964275737107602862624015488365045428485259196990163958234333540615449379784895632506880 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P08LogY) * q11EdgeS005G031082P08LogP6) / ((1 : Rat) - (q11EdgeS005G031082P08LogY ^ 2))))) + ((q11EdgeS005G031082P08LogUp - q11EdgeS005G031082P08LogDown) / q11EdgeS005G031082P08LogDown)) + ((q11EdgeS005G031082P08LogK : Rat) * L2.hi)) = N3.frac (219821585241546303668321427952664467395605167909880218395021893522889429380528014219238410003650876182582410753058135547962056442394038563196088194973652890898812177832155393659) (347992688041098764182759325469685403478426160266835882403146671262011353847214152883253822599661256359898094694946790618609444042037423471509499490717401088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (347992688041098764182759325469685403478426160266835882403146671262011353847214152883253822599661256359898094694946790618609444042037423471509499490717401088000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (694544446808 : Int) * 347992688041098764182759325469685403478426160266835882403146671262011353847214152883253822599661256359898094694946790618609444042037423471509499490717401088000000000000000000000 ≤ (219821585241209743096370199662138447446695168667359024801086619358350353795371798035257603089490226124400702993159881791049057266863827345676333586280633260294079144711066898821 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (219821585241209743096370199662138447446695168667359024801086619358350353795371798035257603089490226124400702993159881791049057266863827345676333586280633260294079144711066898821 : Int) * 1099511627776 < ((694544446808 : Int)+1) * 347992688041098764182759325469685403478426160266835882403146671262011353847214152883253822599661256359898094694946790618609444042037423471509499490717401088000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P08LogY) * q11EdgeS005G031082P08LogP6) / ((1 : Rat) - (q11EdgeS005G031082P08LogY ^ 2))))) + ((q11EdgeS005G031082P08LogK : Rat) * L2.lo))) = N3.frac (694544446808) 1099511627776 := root129_rdn_cert (694544446808 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (347992688041098764182759325469685403478426160266835882403146671262011353847214152883253822599661256359898094694946790618609444042037423471509499490717401088000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((694544446810 : Int)-1) * 347992688041098764182759325469685403478426160266835882403146671262011353847214152883253822599661256359898094694946790618609444042037423471509499490717401088000000000000000000000 < (219821585241546303668321427952664467395605167909880218395021893522889429380528014219238410003650876182582410753058135547962056442394038563196088194973652890898812177832155393659 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (219821585241546303668321427952664467395605167909880218395021893522889429380528014219238410003650876182582410753058135547962056442394038563196088194973652890898812177832155393659 : Int) * 1099511627776 ≤ (694544446810 : Int) * 347992688041098764182759325469685403478426160266835882403146671262011353847214152883253822599661256359898094694946790618609444042037423471509499490717401088000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P08LogY) * q11EdgeS005G031082P08LogP6) / ((1 : Rat) - (q11EdgeS005G031082P08LogY ^ 2))))) + ((q11EdgeS005G031082P08LogUp - q11EdgeS005G031082P08LogDown) / q11EdgeS005G031082P08LogDown)) + ((q11EdgeS005G031082P08LogK : Rat) * L2.hi))) = N3.frac (694544446810) 1099511627776 := root129_rup_cert (694544446810 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G031082P08LogPositive.lo = N3.frac (86818055851) (137438953472) := by simp only [q11EdgeS005G031082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G031082P08LogPositive.hi = N3.frac (347272223405) (549755813888) := by simp only [q11EdgeS005G031082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (694544446808 : Int) * 137438953472 = (86818055851 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P08LogY) * q11EdgeS005G031082P08LogP6) / ((1 : Rat) - (q11EdgeS005G031082P08LogY ^ 2))))) + ((q11EdgeS005G031082P08LogK : Rat) * L2.lo))) = q11EdgeS005G031082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (694544446810 : Int) * 549755813888 = (347272223405 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G031082P08LogY * q11EdgeS005G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P08LogY) * q11EdgeS005G031082P08LogP6) / ((1 : Rat) - (q11EdgeS005G031082P08LogY ^ 2))))) + ((q11EdgeS005G031082P08LogUp - q11EdgeS005G031082P08LogDown) / q11EdgeS005G031082P08LogDown)) + ((q11EdgeS005G031082P08LogK : Rat) * L2.hi))) = q11EdgeS005G031082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G031082P08LogValue : QI := ⟨((86818055851 : Rat) / 137438953472), ((347272223405 : Rat) / 549755813888)⟩
theorem q11EdgeS005G031082P08LogValue_exact : logI q11EdgeS005G031082P08LogArgument = q11EdgeS005G031082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082P08LogArgument q11EdgeS005G031082P08LogK q11EdgeS005G031082P08LogPositive q11EdgeS005G031082P08LogValue q11EdgeS005G031082P08LogK_exact q11EdgeS005G031082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P08LogArgument = N3.frac (389925242248783883275009097188982368886321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 207321460858047141582429878684808025000000 < (389925242248783883275009097188982368886321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P08LogPositive.lo = N3.frac (86818055851) (137438953472) := by simp only [q11EdgeS005G031082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082P08LogPositive.hi = N3.frac (347272223405) (549755813888) := by simp only [q11EdgeS005G031082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082P08LogValue.lo = N3.frac (86818055851) (137438953472) := by simp only [q11EdgeS005G031082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082P08LogValue.hi = N3.frac (347272223405) (549755813888) := by simp only [q11EdgeS005G031082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (86818055851 : Int) * 137438953472 = (86818055851 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P08LogPositive.lo = q11EdgeS005G031082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (347272223405 : Int) * 549755813888 = (347272223405 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082P08LogPositive.hi = q11EdgeS005G031082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082P08AtanMagnitude : Rat := ((587613401845392432889 : Rat) / 211271702365625000000)
def q11EdgeS005G031082P08AtanReduced : Rat := ((211271702365625000000 : Rat) / 587613401845392432889)
def q11EdgeS005G031082P08AtanRatio : Rat := ((257473407617107567111 : Rat) / 2561725309747194731556)
def q11EdgeS005G031082P08AtanDown : Rat := ((13813688593 : Rat) / 137438953472)
def q11EdgeS005G031082P08AtanUp : Rat := ((110509508745 : Rat) / 1099511627776)
def q11EdgeS005G031082P08AtanIndex : Nat := 1
theorem q11EdgeS005G031082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082P08AtanArgument = q11EdgeS005G031082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082P08AtanArgument = N3.frac (-587613401845392432889) (211271702365625000000) := by simp only [q11EdgeS005G031082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-587613401845392432889 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G031082P08AtanArgument) = N3.frac (587613401845392432889) (211271702365625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-587613401845392432889) (211271702365625000000))
  have hBridge8 : q11EdgeS005G031082P08AtanMagnitude = N3.frac (587613401845392432889) (211271702365625000000) := by simp only [q11EdgeS005G031082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (587613401845392432889 : Int) * 211271702365625000000 = (587613401845392432889 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G031082P08AtanArgument) = q11EdgeS005G031082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G031082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082P08AtanMagnitude = q11EdgeS005G031082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G031082P08AtanMagnitude = N3.frac (587613401845392432889) (211271702365625000000) := by simp only [q11EdgeS005G031082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 211271702365625000000 < (587613401845392432889 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G031082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (587613401845392432889 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (587613401845392432889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 211271702365625000000 * (587613401845392432889 : Int) = (211271702365625000000 : Int) * 1 * (587613401845392432889 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G031082P08AtanMagnitude) = N3.frac (211271702365625000000) (587613401845392432889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G031082P08AtanReduced = N3.frac (211271702365625000000) (587613401845392432889) := by simp only [q11EdgeS005G031082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (587613401845392432889 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (587613401845392432889 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (211271702365625000000 : Int) * 587613401845392432889 = (211271702365625000000 : Int) * 587613401845392432889 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G031082P08AtanMagnitude) = q11EdgeS005G031082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G031082P08AtanIndex_exact : atIdx q11EdgeS005G031082P08AtanReduced = q11EdgeS005G031082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G031082P08AtanReduced = N3.frac (211271702365625000000) (587613401845392432889) := by simp only [q11EdgeS005G031082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (587613401845392432889 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 587613401845392432889 ≤ (211271702365625000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (587613401845392432889 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (211271702365625000000 : Int) * 8 < (3 : Int) * 587613401845392432889 := by decide +kernel
  have hBridge25 : q11EdgeS005G031082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G031082P08AtanIndex]
theorem q11EdgeS005G031082P08AtanRatio_exact : (q11EdgeS005G031082P08AtanReduced - (q11EdgeS005G031082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082P08AtanReduced * ((q11EdgeS005G031082P08AtanIndex : Rat) / 4)) = q11EdgeS005G031082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G031082P08AtanReduced = N3.frac (211271702365625000000) (587613401845392432889) := by simp only [q11EdgeS005G031082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G031082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G031082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G031082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (587613401845392432889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2350453607381569731556 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((211271702365625000000 : Int) * 4 - (1 : Int) * 587613401845392432889) * (2350453607381569731556 : Int) = (257473407617107567111 : Int) * 587613401845392432889 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P08AtanReduced - ((q11EdgeS005G031082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (257473407617107567111) (2350453607381569731556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (587613401845392432889 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (587613401845392432889 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (211271702365625000000 : Int) * (1 : Int) * (587613401845392432889 : Int) = (52817925591406250000 : Int) * 587613401845392432889 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P08AtanReduced * ((q11EdgeS005G031082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (52817925591406250000) (587613401845392432889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (587613401845392432889 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (587613401845392432889 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 587613401845392432889 + (52817925591406250000 : Int) * 1) * (587613401845392432889 : Int) = (640431327436798682889 : Int) * 1 * 587613401845392432889 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082P08AtanReduced * ((q11EdgeS005G031082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (640431327436798682889) (587613401845392432889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2350453607381569731556 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (587613401845392432889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2561725309747194731556 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (640431327436798682889 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (257473407617107567111 : Int) * 587613401845392432889 * (2561725309747194731556 : Int) = (257473407617107567111 : Int) * 2350453607381569731556 * (640431327436798682889 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082P08AtanReduced - ((q11EdgeS005G031082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P08AtanReduced * ((q11EdgeS005G031082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (257473407617107567111) (2561725309747194731556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082P08AtanRatio = N3.frac (257473407617107567111) (2561725309747194731556) := by simp only [q11EdgeS005G031082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2561725309747194731556 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2561725309747194731556 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (257473407617107567111 : Int) * 2561725309747194731556 = (257473407617107567111 : Int) * 2561725309747194731556 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082P08AtanReduced - ((q11EdgeS005G031082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P08AtanReduced * ((q11EdgeS005G031082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082P08AtanDown_exact : rdn q11EdgeS005G031082P08AtanRatio = q11EdgeS005G031082P08AtanDown := by
  have hBridge1 : q11EdgeS005G031082P08AtanRatio = N3.frac (257473407617107567111) (2561725309747194731556) := by simp only [q11EdgeS005G031082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2561725309747194731556 : Nat) := by decide +kernel
  have hInt3 : (110509508744 : Int) * 2561725309747194731556 ≤ (257473407617107567111 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (257473407617107567111 : Int) * 1099511627776 < ((110509508744 : Int)+1) * 2561725309747194731556 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082P08AtanRatio) = N3.frac (110509508744) 1099511627776 := root129_rdn_cert (110509508744 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (110509508744 : Int) * 137438953472 = (13813688593 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082P08AtanRatio) = q11EdgeS005G031082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082P08AtanUp_exact : rup q11EdgeS005G031082P08AtanRatio = q11EdgeS005G031082P08AtanUp := by
  have hBridge1 : q11EdgeS005G031082P08AtanRatio = N3.frac (257473407617107567111) (2561725309747194731556) := by simp only [q11EdgeS005G031082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2561725309747194731556 : Nat) := by decide +kernel
  have hInt3 : ((110509508745 : Int)-1) * 2561725309747194731556 < (257473407617107567111 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (257473407617107567111 : Int) * 1099511627776 ≤ (110509508745 : Int) * 2561725309747194731556 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082P08AtanRatio) = N3.frac (110509508745) 1099511627776 := root129_rup_cert (110509508745 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P08AtanUp = N3.frac (110509508745) (1099511627776) := by simp only [q11EdgeS005G031082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (110509508745 : Int) * 1099511627776 = (110509508745 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082P08AtanRatio) = q11EdgeS005G031082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082P08AtanH0 : Rat := ((8305114197980621432373191297416399580497323020113455461763368937701349487668854285020182575495073497633973006302437 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G031082P08AtanH1 : Rat := ((146163640767241468197072282919215519252628461979936777797469586629605147863560591234239408827 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G031082P08AtanH2 : Rat := ((4637370735353729468706648412046008514805943469184968953314439278821797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G031082P08AtanH3 : Rat := ((35049131671733490095984066044560988168880907775 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G031082P08AtanH4 : Rat := ((206066763313364984525783 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G031082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P08AtanP1 : Rat := ((190817992544378319649 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G031082P08AtanP2 : Rat := ((36411506278666419983860404519868819483201 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G031082P08AtanP3 : Rat := ((6947970533612153303018353646205532949906485136566272963716449 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G031082P08AtanP4 : Rat := ((1325797789481364124136679671296534694518792353694016452192003617265027652721206401 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G031082P08AtanP5 : Rat := ((252986072708608196420823597521863109232994577395615713978940482853292580397999419938255854844482873249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G031082P08AtanP6 : Rat := ((48274294535942750311475013850414580694315605349580105416061914301170740609100922033804906070932123743840338765650073169601 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G031082P08AtanH6_exact : hsum (-q11EdgeS005G031082P08AtanDown ^ 2) 6 0 = q11EdgeS005G031082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge8 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (-190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082P08AtanH5_exact : hsum (-q11EdgeS005G031082P08AtanDown ^ 2) 5 1 = q11EdgeS005G031082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge8 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (-190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-190817992544378319649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH6)) = q11EdgeS005G031082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P08AtanDown ^ 2) 5 0 q11EdgeS005G031082P08AtanH6 q11EdgeS005G031082P08AtanH5 q11EdgeS005G031082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_331c1fadaa62dce0 : q11EdgeS005G031082P08AtanH4 = N3.frac (206066763313364984525783) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanH4_exact : hsum (-q11EdgeS005G031082P08AtanDown ^ 2) 4 2 = q11EdgeS005G031082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge8 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (-190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P08AtanH4 = N3.frac (206066763313364984525783) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_331c1fadaa62dce0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-190817992544378319649 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-190817992544378319649 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH5) = N3.frac (-190817992544378319649) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-190817992544378319649 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206066763313364984525783 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH5)) = N3.frac (206066763313364984525783) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206066763313364984525783 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206066763313364984525783 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH5)) = q11EdgeS005G031082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P08AtanDown ^ 2) 4 1 q11EdgeS005G031082P08AtanH5 q11EdgeS005G031082P08AtanH4 q11EdgeS005G031082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af18b2e234367350 : q11EdgeS005G031082P08AtanH3 = N3.frac (35049131671733490095984066044560988168880907775) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanH3_exact : hsum (-q11EdgeS005G031082P08AtanDown ^ 2) 3 3 = q11EdgeS005G031082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge8 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (-190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P08AtanH3 = N3.frac (35049131671733490095984066044560988168880907775) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_af18b2e234367350
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P08AtanH4 = N3.frac (206066763313364984525783) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_331c1fadaa62dce0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-190817992544378319649 : Int) * (206066763313364984525783 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-39321246105573851458358814187716636656010167 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH4) = N3.frac (-39321246105573851458358814187716636656010167) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-39321246105573851458358814187716636656010167 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35049131671733490095984066044560988168880907775 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH4)) = N3.frac (35049131671733490095984066044560988168880907775) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35049131671733490095984066044560988168880907775 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35049131671733490095984066044560988168880907775 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH4)) = q11EdgeS005G031082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P08AtanDown ^ 2) 3 2 q11EdgeS005G031082P08AtanH4 q11EdgeS005G031082P08AtanH3 q11EdgeS005G031082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3c8cab0ebc96f822 : q11EdgeS005G031082P08AtanH2 = N3.frac (4637370735353729468706648412046008514805943469184968953314439278821797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanH2_exact : hsum (-q11EdgeS005G031082P08AtanDown ^ 2) 2 4 = q11EdgeS005G031082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge8 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (-190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P08AtanH2 = N3.frac (4637370735353729468706648412046008514805943469184968953314439278821797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3c8cab0ebc96f822
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P08AtanH3 = N3.frac (35049131671733490095984066044560988168880907775) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_af18b2e234367350
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-190817992544378319649 : Int) * (35049131671733490095984066044560988168880907775 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-6688004946023775143882390356028499880338360404037045807352239370975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH3) = N3.frac (-6688004946023775143882390356028499880338360404037045807352239370975) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-6688004946023775143882390356028499880338360404037045807352239370975 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4637370735353729468706648412046008514805943469184968953314439278821797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH3)) = N3.frac (4637370735353729468706648412046008514805943469184968953314439278821797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4637370735353729468706648412046008514805943469184968953314439278821797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4637370735353729468706648412046008514805943469184968953314439278821797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH3)) = q11EdgeS005G031082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P08AtanDown ^ 2) 2 3 q11EdgeS005G031082P08AtanH3 q11EdgeS005G031082P08AtanH2 q11EdgeS005G031082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_72e259bc64344d0b : q11EdgeS005G031082P08AtanH1 = N3.frac (146163640767241468197072282919215519252628461979936777797469586629605147863560591234239408827) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanH1_exact : hsum (-q11EdgeS005G031082P08AtanDown ^ 2) 1 5 = q11EdgeS005G031082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge8 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (-190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P08AtanH1 = N3.frac (146163640767241468197072282919215519252628461979936777797469586629605147863560591234239408827) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_72e259bc64344d0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P08AtanH2 = N3.frac (4637370735353729468706648412046008514805943469184968953314439278821797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3c8cab0ebc96f822
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-190817992544378319649 : Int) * (4637370735353729468706648412046008514805943469184968953314439278821797 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-884893774404246155431140212836466748274412687822995295326802058164252213105277243374589253 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH2) = N3.frac (-884893774404246155431140212836466748274412687822995295326802058164252213105277243374589253) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-884893774404246155431140212836466748274412687822995295326802058164252213105277243374589253 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146163640767241468197072282919215519252628461979936777797469586629605147863560591234239408827 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH2)) = N3.frac (146163640767241468197072282919215519252628461979936777797469586629605147863560591234239408827) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146163640767241468197072282919215519252628461979936777797469586629605147863560591234239408827 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146163640767241468197072282919215519252628461979936777797469586629605147863560591234239408827 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH2)) = q11EdgeS005G031082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P08AtanDown ^ 2) 1 4 q11EdgeS005G031082P08AtanH2 q11EdgeS005G031082P08AtanH1 q11EdgeS005G031082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_69b98f5a92663be7 : q11EdgeS005G031082P08AtanH0 = N3.frac (8305114197980621432373191297416399580497323020113455461763368937701349487668854285020182575495073497633973006302437) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanH0_exact : hsum (-q11EdgeS005G031082P08AtanDown ^ 2) 0 6 = q11EdgeS005G031082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge8 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (-190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P08AtanH0 = N3.frac (8305114197980621432373191297416399580497323020113455461763368937701349487668854285020182575495073497633973006302437) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_69b98f5a92663be7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P08AtanH1 = N3.frac (146163640767241468197072282919215519252628461979936777797469586629605147863560591234239408827) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_72e259bc64344d0b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-190817992544378319649 : Int) * (146163640767241468197072282919215519252628461979936777797469586629605147863560591234239408827 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-27890652514182673495148176887654486555978772621088770685412595850373286881794809739975662613827423715817398141723 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH1) = N3.frac (-27890652514182673495148176887654486555978772621088770685412595850373286881794809739975662613827423715817398141723) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-27890652514182673495148176887654486555978772621088770685412595850373286881794809739975662613827423715817398141723 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8305114197980621432373191297416399580497323020113455461763368937701349487668854285020182575495073497633973006302437 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH1)) = N3.frac (8305114197980621432373191297416399580497323020113455461763368937701349487668854285020182575495073497633973006302437) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8305114197980621432373191297416399580497323020113455461763368937701349487668854285020182575495073497633973006302437 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8305114197980621432373191297416399580497323020113455461763368937701349487668854285020182575495073497633973006302437 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P08AtanDown ^ 2)) * q11EdgeS005G031082P08AtanH1)) = q11EdgeS005G031082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P08AtanDown ^ 2) 0 5 q11EdgeS005G031082P08AtanH1 q11EdgeS005G031082P08AtanH0 q11EdgeS005G031082P08AtanH1_exact hBridge33
theorem q11EdgeS005G031082P08AtanP0_exact : (q11EdgeS005G031082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G031082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7676dce648bd81e3 : q11EdgeS005G031082P08AtanP1 = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanP1_exact : (q11EdgeS005G031082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G031082P08AtanP1 = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7676dce648bd81e3
  have hBridge2 : q11EdgeS005G031082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge10 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (190817992544378319649 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P08AtanP0 * (q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (190817992544378319649 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (190817992544378319649 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P08AtanP0 * (q11EdgeS005G031082P08AtanDown ^ 2)) = q11EdgeS005G031082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P08AtanDown ^ 2) 0 q11EdgeS005G031082P08AtanP0 q11EdgeS005G031082P08AtanP1 q11EdgeS005G031082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b603fa1934b0f1c6 : q11EdgeS005G031082P08AtanP2 = N3.frac (36411506278666419983860404519868819483201) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanP2_exact : (q11EdgeS005G031082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G031082P08AtanP2 = N3.frac (36411506278666419983860404519868819483201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b603fa1934b0f1c6
  have hBridge2 : q11EdgeS005G031082P08AtanP1 = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7676dce648bd81e3
  have hBridge3 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge10 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (190817992544378319649 : Int) * (190817992544378319649 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (36411506278666419983860404519868819483201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P08AtanP1 * (q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (36411506278666419983860404519868819483201) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36411506278666419983860404519868819483201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (36411506278666419983860404519868819483201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P08AtanP1 * (q11EdgeS005G031082P08AtanDown ^ 2)) = q11EdgeS005G031082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P08AtanDown ^ 2) 1 q11EdgeS005G031082P08AtanP1 q11EdgeS005G031082P08AtanP2 q11EdgeS005G031082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_316abde3c6b11b00 : q11EdgeS005G031082P08AtanP3 = N3.frac (6947970533612153303018353646205532949906485136566272963716449) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanP3_exact : (q11EdgeS005G031082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G031082P08AtanP3 = N3.frac (6947970533612153303018353646205532949906485136566272963716449) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_316abde3c6b11b00
  have hBridge2 : q11EdgeS005G031082P08AtanP2 = N3.frac (36411506278666419983860404519868819483201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b603fa1934b0f1c6
  have hBridge3 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge10 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36411506278666419983860404519868819483201 : Int) * (190817992544378319649 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (6947970533612153303018353646205532949906485136566272963716449 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P08AtanP2 * (q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (6947970533612153303018353646205532949906485136566272963716449) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6947970533612153303018353646205532949906485136566272963716449 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (6947970533612153303018353646205532949906485136566272963716449 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P08AtanP2 * (q11EdgeS005G031082P08AtanDown ^ 2)) = q11EdgeS005G031082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P08AtanDown ^ 2) 2 q11EdgeS005G031082P08AtanP2 q11EdgeS005G031082P08AtanP3 q11EdgeS005G031082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ca92db94ddd4e95d : q11EdgeS005G031082P08AtanP4 = N3.frac (1325797789481364124136679671296534694518792353694016452192003617265027652721206401) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanP4_exact : (q11EdgeS005G031082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G031082P08AtanP4 = N3.frac (1325797789481364124136679671296534694518792353694016452192003617265027652721206401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ca92db94ddd4e95d
  have hBridge2 : q11EdgeS005G031082P08AtanP3 = N3.frac (6947970533612153303018353646205532949906485136566272963716449) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_316abde3c6b11b00
  have hBridge3 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge10 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6947970533612153303018353646205532949906485136566272963716449 : Int) * (190817992544378319649 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1325797789481364124136679671296534694518792353694016452192003617265027652721206401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P08AtanP3 * (q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (1325797789481364124136679671296534694518792353694016452192003617265027652721206401) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1325797789481364124136679671296534694518792353694016452192003617265027652721206401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1325797789481364124136679671296534694518792353694016452192003617265027652721206401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P08AtanP3 * (q11EdgeS005G031082P08AtanDown ^ 2)) = q11EdgeS005G031082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P08AtanDown ^ 2) 3 q11EdgeS005G031082P08AtanP3 q11EdgeS005G031082P08AtanP4 q11EdgeS005G031082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e084d062f08bcab : q11EdgeS005G031082P08AtanP5 = N3.frac (252986072708608196420823597521863109232994577395615713978940482853292580397999419938255854844482873249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanP5_exact : (q11EdgeS005G031082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G031082P08AtanP5 = N3.frac (252986072708608196420823597521863109232994577395615713978940482853292580397999419938255854844482873249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0e084d062f08bcab
  have hBridge2 : q11EdgeS005G031082P08AtanP4 = N3.frac (1325797789481364124136679671296534694518792353694016452192003617265027652721206401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ca92db94ddd4e95d
  have hBridge3 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge10 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1325797789481364124136679671296534694518792353694016452192003617265027652721206401 : Int) * (190817992544378319649 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (252986072708608196420823597521863109232994577395615713978940482853292580397999419938255854844482873249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P08AtanP4 * (q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (252986072708608196420823597521863109232994577395615713978940482853292580397999419938255854844482873249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252986072708608196420823597521863109232994577395615713978940482853292580397999419938255854844482873249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (252986072708608196420823597521863109232994577395615713978940482853292580397999419938255854844482873249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P08AtanP4 * (q11EdgeS005G031082P08AtanDown ^ 2)) = q11EdgeS005G031082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P08AtanDown ^ 2) 4 q11EdgeS005G031082P08AtanP4 q11EdgeS005G031082P08AtanP5 q11EdgeS005G031082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_34a0d07c1eae3113 : q11EdgeS005G031082P08AtanP6 = N3.frac (48274294535942750311475013850414580694315605349580105416061914301170740609100922033804906070932123743840338765650073169601) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanP6_exact : (q11EdgeS005G031082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G031082P08AtanP6 = N3.frac (48274294535942750311475013850414580694315605349580105416061914301170740609100922033804906070932123743840338765650073169601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_34a0d07c1eae3113
  have hBridge2 : q11EdgeS005G031082P08AtanP5 = N3.frac (252986072708608196420823597521863109232994577395615713978940482853292580397999419938255854844482873249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0e084d062f08bcab
  have hBridge3 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13813688593 : Int) * (13813688593 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (190817992544378319649 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P08AtanDown ^ 2) = (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanDown) := pow_two q11EdgeS005G031082P08AtanDown
  have hBridge10 : (q11EdgeS005G031082P08AtanDown ^ 2) = N3.frac (190817992544378319649) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252986072708608196420823597521863109232994577395615713978940482853292580397999419938255854844482873249 : Int) * (190817992544378319649 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (48274294535942750311475013850414580694315605349580105416061914301170740609100922033804906070932123743840338765650073169601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P08AtanP5 * (q11EdgeS005G031082P08AtanDown ^ 2)) = N3.frac (48274294535942750311475013850414580694315605349580105416061914301170740609100922033804906070932123743840338765650073169601) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48274294535942750311475013850414580694315605349580105416061914301170740609100922033804906070932123743840338765650073169601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (48274294535942750311475013850414580694315605349580105416061914301170740609100922033804906070932123743840338765650073169601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P08AtanP5 * (q11EdgeS005G031082P08AtanDown ^ 2)) = q11EdgeS005G031082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P08AtanDown ^ 2) 5 q11EdgeS005G031082P08AtanP5 q11EdgeS005G031082P08AtanP6 q11EdgeS005G031082P08AtanP5_exact hBridge19
def q11EdgeS005G031082P08AtanSeries : QI := ⟨((28172040319651216868448476433249415482013789395125153332285201128463377868159639263042597667298622886822590119125035465998957031661487482755926284327 : Rat) / (45045 * 2 ^ 481)), ((28172040319911622879975001187973078060174728438916453637490789553729769330160259519244545775176687473746673917825606729144590978478115150927636637657 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G031082P08AtanShifted : QI := ⟨((9257262197795043346796295428676274352120808165400856784696844821442922814494425774783354050036126633501596066804660838803623067839790245687921889509826920346319223 : Rat) / (4295825958251953125 * 2 ^ 481)), ((9257262197819877599353001037856686459436946931942855934989753569937239484336423222482638373516600147711091663914508026466626184758934181223830795453496636537276041 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G031082P08AtanPositive : QI := ⟨((32873029821573098999790308808011445022782654550872061460250477713800531150615573781269339431160348417694157629771435630152992402851181347667031850729253075166460279 : Rat) / (4295825958251953125 * 2 ^ 481)), ((32873029821597933252481119301767685558426910733048247523311221701072336171793526586755112163659468498636364244883311279120559427500774732101566563542881231004731017 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G031082P08AtanValue : QI := ⟨((-1347612305227 : Rat) / 1099511627776), ((-1347612305225 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c985dbad578866ac : q11EdgeS005G031082P08AtanSeries.lo = N3.frac (28172040319651216868448476433249415482013789395125153332285201128463377868159639263042597667298622886822590119125035465998957031661487482755926284327) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce40296728cc2010 : q11EdgeS005G031082P08AtanSeries.hi = N3.frac (28172040319911622879975001187973078060174728438916453637490789553729769330160259519244545775176687473746673917825606729144590978478115150927636637657) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanSeries_exact : atser q11EdgeS005G031082P08AtanRatio = q11EdgeS005G031082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082P08AtanRatio q11EdgeS005G031082P08AtanDown q11EdgeS005G031082P08AtanUp q11EdgeS005G031082P08AtanH0 q11EdgeS005G031082P08AtanP6 q11EdgeS005G031082P08AtanSeries
    q11EdgeS005G031082P08AtanDown_exact q11EdgeS005G031082P08AtanUp_exact q11EdgeS005G031082P08AtanH0_exact q11EdgeS005G031082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P08AtanDown = N3.frac (13813688593) (137438953472) := by simp only [q11EdgeS005G031082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P08AtanUp = N3.frac (110509508745) (1099511627776) := by simp only [q11EdgeS005G031082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P08AtanH0 = N3.frac (8305114197980621432373191297416399580497323020113455461763368937701349487668854285020182575495073497633973006302437) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_69b98f5a92663be7
  have hBridge7 : q11EdgeS005G031082P08AtanP6 = N3.frac (48274294535942750311475013850414580694315605349580105416061914301170740609100922033804906070932123743840338765650073169601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_34a0d07c1eae3113
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (13813688593 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G031082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13813688593 : Int) * (8305114197980621432373191297416399580497323020113455461763368937701349487668854285020182575495073497633973006302437 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (114724261260207253915424873544127789256245856269977549277974197159975659058517646598362466817893658101963025406429891095001141 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanH0) = N3.frac (114724261260207253915424873544127789256245856269977549277974197159975659058517646598362466817893658101963025406429891095001141) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13813688593 : Int) * (48274294535942750311475013850414580694315605349580105416061914301170740609100922033804906070932123743840338765650073169601 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (666846071766274598478669595829988901657945497559384479525591984563825826097299278684153191379471526637551741620316115972532688061393 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanP6) = N3.frac (666846071766274598478669595829988901657945497559384479525591984563825826097299278684153191379471526637551741620316115972532688061393) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (666846071766274598478669595829988901657945497559384479525591984563825826097299278684153191379471526637551741620316115972532688061393 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (666846071766274598478669595829988901657945497559384479525591984563825826097299278684153191379471526637551741620316115972532688061393 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanP6) / (13 : Rat)) = N3.frac (666846071766274598478669595829988901657945497559384479525591984563825826097299278684153191379471526637551741620316115972532688061393) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((114724261260207253915424873544127789256245856269977549277974197159975659058517646598362466817893658101963025406429891095001141 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (666846071766274598478669595829988901657945497559384479525591984563825826097299278684153191379471526637551741620316115972532688061393 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (28172040319651216868448476433249415482013789395125153332285201128463377868159639263042597667298622886822590119125035465998957031661487482755926284327 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanH0) - ((q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanP6) / (13 : Rat))) = N3.frac (28172040319651216868448476433249415482013789395125153332285201128463377868159639263042597667298622886822590119125035465998957031661487482755926284327) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((114724261260207253915424873544127789256245856269977549277974197159975659058517646598362466817893658101963025406429891095001141 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (666846071766274598478669595829988901657945497559384479525591984563825826097299278684153191379471526637551741620316115972532688061393 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (28172040319655838111725816716216872662312891218213642894583287662906490220612666576017451951299904068438849856804633699568385822345177134284191737817 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanH0) + ((q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanP6) / (13 : Rat))) = N3.frac (28172040319655838111725816716216872662312891218213642894583287662906490220612666576017451951299904068438849856804633699568385822345177134284191737817) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((110509508745 : Int) * 137438953472 - (13813688593 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082P08AtanUp - q11EdgeS005G031082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((28172040319655838111725816716216872662312891218213642894583287662906490220612666576017451951299904068438849856804633699568385822345177134284191737817 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (28172040319911622879975001187973078060174728438916453637490789553729769330160259519244545775176687473746673917825606729144590978478115150927636637657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanH0) + ((q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P08AtanUp - q11EdgeS005G031082P08AtanDown)) = N3.frac (28172040319911622879975001187973078060174728438916453637490789553729769330160259519244545775176687473746673917825606729144590978478115150927636637657) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G031082P08AtanSeries.lo = N3.frac (28172040319651216868448476433249415482013789395125153332285201128463377868159639263042597667298622886822590119125035465998957031661487482755926284327) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c985dbad578866ac
  have hBridge52 : q11EdgeS005G031082P08AtanSeries.hi = N3.frac (28172040319911622879975001187973078060174728438916453637490789553729769330160259519244545775176687473746673917825606729144590978478115150927636637657) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ce40296728cc2010
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (28172040319651216868448476433249415482013789395125153332285201128463377868159639263042597667298622886822590119125035465998957031661487482755926284327 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (28172040319651216868448476433249415482013789395125153332285201128463377868159639263042597667298622886822590119125035465998957031661487482755926284327 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanH0) - ((q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanP6) / (13 : Rat))) = q11EdgeS005G031082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (28172040319911622879975001187973078060174728438916453637490789553729769330160259519244545775176687473746673917825606729144590978478115150927636637657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (28172040319911622879975001187973078060174728438916453637490789553729769330160259519244545775176687473746673917825606729144590978478115150927636637657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanH0) + ((q11EdgeS005G031082P08AtanDown * q11EdgeS005G031082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P08AtanUp - q11EdgeS005G031082P08AtanDown)) = q11EdgeS005G031082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8408c0b7c3b5aedb : q11EdgeS005G031082P08AtanShifted.lo = N3.frac (9257262197795043346796295428676274352120808165400856784696844821442922814494425774783354050036126633501596066804660838803623067839790245687921889509826920346319223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58a891182fe35026 : q11EdgeS005G031082P08AtanShifted.hi = N3.frac (9257262197819877599353001037856686459436946931942855934989753569937239484336423222482638373516600147711091663914508026466626184758934181223830795453496636537276041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanShifted_exact : atanS q11EdgeS005G031082P08AtanReduced = q11EdgeS005G031082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082P08AtanReduced q11EdgeS005G031082P08AtanRatio q11EdgeS005G031082P08AtanIndex q11EdgeS005G031082P08AtanSeries q11EdgeS005G031082P08AtanShifted
    q11EdgeS005G031082P08AtanIndex_exact q11EdgeS005G031082P08AtanRatio_exact q11EdgeS005G031082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P08AtanSeries.lo = N3.frac (28172040319651216868448476433249415482013789395125153332285201128463377868159639263042597667298622886822590119125035465998957031661487482755926284327) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c985dbad578866ac
  have hBridge9 : q11EdgeS005G031082P08AtanSeries.hi = N3.frac (28172040319911622879975001187973078060174728438916453637490789553729769330160259519244545775176687473746673917825606729144590978478115150927636637657) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ce40296728cc2010
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (28172040319651216868448476433249415482013789395125153332285201128463377868159639263042597667298622886822590119125035465998957031661487482755926284327 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (9257262197795043346796295428676274352120808165400856784696844821442922814494425774783354050036126633501596066804660838803623067839790245687921889509826920346319223 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G031082P08AtanSeries.lo) = N3.frac (9257262197795043346796295428676274352120808165400856784696844821442922814494425774783354050036126633501596066804660838803623067839790245687921889509826920346319223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (28172040319911622879975001187973078060174728438916453637490789553729769330160259519244545775176687473746673917825606729144590978478115150927636637657 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (9257262197819877599353001037856686459436946931942855934989753569937239484336423222482638373516600147711091663914508026466626184758934181223830795453496636537276041 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G031082P08AtanSeries.hi) = N3.frac (9257262197819877599353001037856686459436946931942855934989753569937239484336423222482638373516600147711091663914508026466626184758934181223830795453496636537276041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082P08AtanShifted.lo = N3.frac (9257262197795043346796295428676274352120808165400856784696844821442922814494425774783354050036126633501596066804660838803623067839790245687921889509826920346319223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8408c0b7c3b5aedb
  have hBridge21 : q11EdgeS005G031082P08AtanShifted.hi = N3.frac (9257262197819877599353001037856686459436946931942855934989753569937239484336423222482638373516600147711091663914508026466626184758934181223830795453496636537276041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_58a891182fe35026
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9257262197795043346796295428676274352120808165400856784696844821442922814494425774783354050036126633501596066804660838803623067839790245687921889509826920346319223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (9257262197795043346796295428676274352120808165400856784696844821442922814494425774783354050036126633501596066804660838803623067839790245687921889509826920346319223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G031082P08AtanSeries.lo) = q11EdgeS005G031082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9257262197819877599353001037856686459436946931942855934989753569937239484336423222482638373516600147711091663914508026466626184758934181223830795453496636537276041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (9257262197819877599353001037856686459436946931942855934989753569937239484336423222482638373516600147711091663914508026466626184758934181223830795453496636537276041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G031082P08AtanSeries.hi) = q11EdgeS005G031082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_730240605c03b005 : q11EdgeS005G031082P08AtanPositive.lo = N3.frac (32873029821573098999790308808011445022782654550872061460250477713800531150615573781269339431160348417694157629771435630152992402851181347667031850729253075166460279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0319bf71adb66eb1 : q11EdgeS005G031082P08AtanPositive.hi = N3.frac (32873029821597933252481119301767685558426910733048247523311221701072336171793526586755112163659468498636364244883311279120559427500774732101566563542881231004731017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G031082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P08AtanPositive_exact : atanP q11EdgeS005G031082P08AtanMagnitude = q11EdgeS005G031082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082P08AtanMagnitude q11EdgeS005G031082P08AtanReduced q11EdgeS005G031082P08AtanShifted q11EdgeS005G031082P08AtanPositive
    q11EdgeS005G031082P08AtanReduced_exact q11EdgeS005G031082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P08AtanMagnitude = N3.frac (587613401845392432889) (211271702365625000000) := by simp only [q11EdgeS005G031082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 211271702365625000000 < (587613401845392432889 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G031082P08AtanShifted.lo = N3.frac (9257262197795043346796295428676274352120808165400856784696844821442922814494425774783354050036126633501596066804660838803623067839790245687921889509826920346319223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8408c0b7c3b5aedb
  have hBridge24 : q11EdgeS005G031082P08AtanShifted.hi = N3.frac (9257262197819877599353001037856686459436946931942855934989753569937239484336423222482638373516600147711091663914508026466626184758934181223830795453496636537276041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_58a891182fe35026
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (9257262197819877599353001037856686459436946931942855934989753569937239484336423222482638373516600147711091663914508026466626184758934181223830795453496636537276041 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (32873029821573098999790308808011445022782654550872061460250477713800531150615573781269339431160348417694157629771435630152992402851181347667031850729253075166460279 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P08AtanShifted.hi) = N3.frac (32873029821573098999790308808011445022782654550872061460250477713800531150615573781269339431160348417694157629771435630152992402851181347667031850729253075166460279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (9257262197795043346796295428676274352120808165400856784696844821442922814494425774783354050036126633501596066804660838803623067839790245687921889509826920346319223 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (32873029821597933252481119301767685558426910733048247523311221701072336171793526586755112163659468498636364244883311279120559427500774732101566563542881231004731017 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P08AtanShifted.lo) = N3.frac (32873029821597933252481119301767685558426910733048247523311221701072336171793526586755112163659468498636364244883311279120559427500774732101566563542881231004731017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082P08AtanPositive.lo = N3.frac (32873029821573098999790308808011445022782654550872061460250477713800531150615573781269339431160348417694157629771435630152992402851181347667031850729253075166460279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_730240605c03b005
  have hBridge46 : q11EdgeS005G031082P08AtanPositive.hi = N3.frac (32873029821597933252481119301767685558426910733048247523311221701072336171793526586755112163659468498636364244883311279120559427500774732101566563542881231004731017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0319bf71adb66eb1
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (32873029821573098999790308808011445022782654550872061460250477713800531150615573781269339431160348417694157629771435630152992402851181347667031850729253075166460279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (32873029821573098999790308808011445022782654550872061460250477713800531150615573781269339431160348417694157629771435630152992402851181347667031850729253075166460279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P08AtanShifted.hi) = q11EdgeS005G031082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (32873029821597933252481119301767685558426910733048247523311221701072336171793526586755112163659468498636364244883311279120559427500774732101566563542881231004731017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (32873029821597933252481119301767685558426910733048247523311221701072336171793526586755112163659468498636364244883311279120559427500774732101566563542881231004731017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P08AtanShifted.lo) = q11EdgeS005G031082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082P08AtanValue_exact : atanI q11EdgeS005G031082P08AtanArgument = q11EdgeS005G031082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082P08AtanArgument q11EdgeS005G031082P08AtanMagnitude q11EdgeS005G031082P08AtanPositive q11EdgeS005G031082P08AtanValue
    q11EdgeS005G031082P08AtanMagnitude_exact q11EdgeS005G031082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P08AtanArgument = N3.frac (-587613401845392432889) (211271702365625000000) := by simp only [q11EdgeS005G031082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-587613401845392432889 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P08AtanPositive.lo = N3.frac (32873029821573098999790308808011445022782654550872061460250477713800531150615573781269339431160348417694157629771435630152992402851181347667031850729253075166460279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_730240605c03b005
  have hBridge10 : q11EdgeS005G031082P08AtanPositive.hi = N3.frac (32873029821597933252481119301767685558426910733048247523311221701072336171793526586755112163659468498636364244883311279120559427500774732101566563542881231004731017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0319bf71adb66eb1
  have hBridge11 : (-q11EdgeS005G031082P08AtanPositive.hi) = N3.frac (-32873029821597933252481119301767685558426910733048247523311221701072336171793526586755112163659468498636364244883311279120559427500774732101566563542881231004731017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (32873029821597933252481119301767685558426910733048247523311221701072336171793526586755112163659468498636364244883311279120559427500774732101566563542881231004731017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1347612305227 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-32873029821597933252481119301767685558426910733048247523311221701072336171793526586755112163659468498636364244883311279120559427500774732101566563542881231004731017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12446404666018530589422630429260863474087658697215089408981761215006529664910246432414578250763399316766850531024987820397768166049144304524088120949519541294071808 rfl
  have hInt14 : (-32873029821597933252481119301767685558426910733048247523311221701072336171793526586755112163659468498636364244883311279120559427500774732101566563542881231004731017 : Int) * 1099511627776 < ((-1347612305227 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14374572249147155076200852697576519079479389058282580858209310342291152138819066914127625349642292944145931015064901959327393207942543624938695879050480458705928191 rfl
  have hBridge15 : (rdn (-q11EdgeS005G031082P08AtanPositive.hi)) = N3.frac (-1347612305227) 1099511627776 := root129_rdn_cert (-1347612305227 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G031082P08AtanPositive.lo) = N3.frac (-32873029821573098999790308808011445022782654550872061460250477713800531150615573781269339431160348417694157629771435630152992402851181347667031850729253075166460279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (32873029821573098999790308808011445022782654550872061460250477713800531150615573781269339431160348417694157629771435630152992402851181347667031850729253075166460279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1347612305225 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (-32873029821573098999790308808011445022782654550872061460250477713800531150615573781269339431160348417694157629771435630152992402851181347667031850729253075166460279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12930977351526398950465463206833744649810147161081025352617653842769889984148812605175311334812178218827584129761091143528144928193659769950282663071576476662890495 rfl
  have hInt19 : (-32873029821573098999790308808011445022782654550872061460250477713800531150615573781269339431160348417694157629771435630152992402851181347667031850729253075166460279 : Int) * 1099511627776 ≤ (-1347612305225 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13889999563639286715158019920003637903756900594416644914573417714527791819580500741366892265593514042085197416328798636197016445798028159512501336928423523337109504 rfl
  have hBridge20 : (rup (-q11EdgeS005G031082P08AtanPositive.lo)) = N3.frac (-1347612305225) 1099511627776 := root129_rup_cert (-1347612305225 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P08AtanValue.lo = N3.frac (-1347612305227) (1099511627776) := by simp only [q11EdgeS005G031082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G031082P08AtanValue.hi = N3.frac (-1347612305225) (1099511627776) := by simp only [q11EdgeS005G031082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1347612305227 : Int) * 1099511627776 = (-1347612305227 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G031082P08AtanPositive.hi)) = q11EdgeS005G031082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1347612305225 : Int) * 1099511627776 = (-1347612305225 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G031082P08AtanPositive.lo)) = q11EdgeS005G031082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G031082P08 : EV := ⟨⟨((172748454321 : Rat) / 549755813888), ((345496908645 : Rat) / 1099511627776)⟩, ⟨((86818055851 : Rat) / 274877906944), ((347272223405 : Rat) / 1099511627776)⟩, ⟨((-1347612305227 : Rat) / 1099511627776), ((-1347612305225 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G031082P08AtU_exact : edge q11EdgeS005G031082P08U q11EdgeS005G031082Y = q11EdgeS005G031082P08 := by
  refine q11Edge082_exact q11EdgeS005G031082P08U q11EdgeS005G031082Y q11EdgeS005G031082P08LogArgument q11EdgeS005G031082P08AtanArgument q11EdgeS005G031082P08LogValue q11EdgeS005G031082P08AtanValue q11EdgeS005G031082P08
    q11EdgeS005G031082P08LogArgument_exact q11EdgeS005G031082P08AtanArgument_exact q11EdgeS005G031082P08LogValue_exact q11EdgeS005G031082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P08U = N3.frac (-587613401845392432889) (455325664616049445000) := by simp only [q11EdgeS005G031082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-587613401845392432889 : Int) * 1 < (0 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G031082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082P08LogValue.lo = N3.frac (86818055851) (137438953472) := by simp only [q11EdgeS005G031082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082P08LogValue.hi = N3.frac (347272223405) (549755813888) := by simp only [q11EdgeS005G031082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (86818055851 : Int) * (274877906944 : Int) = (86818055851 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.lo) = N3.frac (86818055851) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (347272223405 : Int) * (1099511627776 : Int) = (347272223405 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.hi) = N3.frac (347272223405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082P08AtanValue.lo = N3.frac (-1347612305227) (1099511627776) := by simp only [q11EdgeS005G031082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082P08AtanValue.hi = N3.frac (-1347612305225) (1099511627776) := by simp only [q11EdgeS005G031082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((347272223405 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-752239404371 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.hi) - (1 : Rat)) = N3.frac (-752239404371) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-587613401845392432889 : Int) * (-752239404371 : Int) * (500635862670181571326451384320000 : Int) = (442025955404595075947171950757819 : Int) * 455325664616049445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.hi) - (1 : Rat))) = N3.frac (442025955404595075947171950757819) (500635862670181571326451384320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (-1347612305227 : Int) * (12515896566754539283161284608 : Int) = (-7117808646354313386315546875 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082P08AtanValue.lo) = N3.frac (-7117808646354313386315546875) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((442025955404595075947171950757819 : Int) * 12515896566754539283161284608 + (-7117808646354313386315546875 : Int) * 500635862670181571326451384320000) * (500635862670181571326451384320000 : Int) = (157313609550422540494550075757819 : Int) * 500635862670181571326451384320000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P08AtanValue.lo)) = N3.frac (157313609550422540494550075757819) (500635862670181571326451384320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((86818055851 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-188059851093 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.lo) - (1 : Rat)) = N3.frac (-188059851093) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (125158965667545392831612846080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-587613401845392432889 : Int) * (-188059851093 : Int) * (125158965667545392831612846080000 : Int) = (110506488851295672337254335797677 : Int) * 455325664616049445000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.lo) - (1 : Rat))) = N3.frac (110506488851295672337254335797677) (125158965667545392831612846080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (-1347612305225 : Int) * (12515896566754539283161284608 : Int) = (-7117808646343749801197265625 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082P08AtanValue.hi) = N3.frac (-7117808646343749801197265625) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (125158965667545392831612846080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (125158965667545392831612846080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((110506488851295672337254335797677 : Int) * 12515896566754539283161284608 + (-7117808646343749801197265625 : Int) * 125158965667545392831612846080000) * (125158965667545392831612846080000 : Int) = (39328402387858174325281679547677 : Int) * 125158965667545392831612846080000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P08AtanValue.hi)) = N3.frac (39328402387858174325281679547677) (125158965667545392831612846080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (500635862670181571326451384320000 : Nat) := by decide +kernel
  have hInt79 : (345496908642 : Int) * 500635862670181571326451384320000 ≤ (157313609550422540494550075757819 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (157313609550422540494550075757819 : Int) * 1099511627776 < ((345496908642 : Int)+1) * 500635862670181571326451384320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P08AtanValue.lo))) = N3.frac (345496908642) 1099511627776 := root129_rdn_cert (345496908642 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (125158965667545392831612846080000 : Nat) := by decide +kernel
  have hInt83 : ((345496908645 : Int)-1) * 125158965667545392831612846080000 < (39328402387858174325281679547677 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (39328402387858174325281679547677 : Int) * 1099511627776 ≤ (345496908645 : Int) * 125158965667545392831612846080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P08AtanValue.hi))) = N3.frac (345496908645) 1099511627776 := root129_rup_cert (345496908645 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082P08.g.lo = N3.frac (172748454321) (549755813888) := by simp only [q11EdgeS005G031082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (345496908642 : Int) * 549755813888 = (172748454321 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P08AtanValue.lo))) = q11EdgeS005G031082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082P08.g.hi = N3.frac (345496908645) (1099511627776) := by simp only [q11EdgeS005G031082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (345496908645 : Int) * 1099511627776 = (345496908645 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P08AtanValue.hi))) = q11EdgeS005G031082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082P08.l.lo = N3.frac (86818055851) (274877906944) := by simp only [q11EdgeS005G031082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (86818055851 : Int) * 274877906944 = (86818055851 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.lo) = q11EdgeS005G031082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082P08.l.hi = N3.frac (347272223405) (1099511627776) := by simp only [q11EdgeS005G031082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (347272223405 : Int) * 1099511627776 = (347272223405 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P08LogValue.hi) = q11EdgeS005G031082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082P08.a.lo = N3.frac (-1347612305227) (1099511627776) := by simp only [q11EdgeS005G031082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1347612305227 : Int) * 1099511627776 = (-1347612305227 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082P08AtanValue.lo = q11EdgeS005G031082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082P08.a.hi = N3.frac (-1347612305225) (1099511627776) := by simp only [q11EdgeS005G031082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1347612305225 : Int) * 1099511627776 = (-1347612305225 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082P08AtanValue.hi = q11EdgeS005G031082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082P08_exact : edge (q11EdgeS005G031082X - pinnedEdge 8) q11EdgeS005G031082Y = q11EdgeS005G031082P08 := by
  rw [q11EdgeS005G031082P08U_exact]
  exact q11EdgeS005G031082P08AtU_exact

end Li2Lean.P0.Q11Data
end
