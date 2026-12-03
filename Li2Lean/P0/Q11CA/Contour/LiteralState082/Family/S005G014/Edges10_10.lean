/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G014.Coordinates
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

def q11EdgeS005G014082F01U : Rat := ((507035320471122566749 : Rat) / 227664057987200005000)
def q11EdgeS005G014082F01LogArgument : Rat := ((318350267298275490052034184760165960429001 : Rat) / 51830923299199166392004419872000025000000)
def q11EdgeS005G014082F01AtanArgument : Rat := ((507035320471122566749 : Rat) / 247518587368750000000)
theorem q11EdgeS005G014082F01U_exact : q11EdgeS005G014082X + frequencyEdge 1 = q11EdgeS005G014082F01U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 2 + (3 : Int) * 227664057987200005000) * (227664057987200005000 : Int) = (507035320471122566749 : Int) * 227664057987200005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X + frequencyEdge 1) = N3.frac (507035320471122566749) (227664057987200005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082F01U = N3.frac (507035320471122566749) (227664057987200005000) := by simp only [q11EdgeS005G014082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (507035320471122566749 : Int) * 227664057987200005000 = (507035320471122566749 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X + frequencyEdge 1) = q11EdgeS005G014082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082F01LogArgument_exact : q11EdgeS005G014082F01U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082F01LogArgument := by
  have hBridge1 : q11EdgeS005G014082F01U = N3.frac (507035320471122566749) (227664057987200005000) := by simp only [q11EdgeS005G014082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (507035320471122566749 : Int) * (507035320471122566749 : Int) * (51830923299199166392004419872000025000000 : Int) = (257084816205253963003557622260165960429001 : Int) * 227664057987200005000 * 227664057987200005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F01U * q11EdgeS005G014082F01U) = N3.frac (257084816205253963003557622260165960429001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01U ^ 2) = (q11EdgeS005G014082F01U * q11EdgeS005G014082F01U) := pow_two q11EdgeS005G014082F01U
  have hBridge8 : (q11EdgeS005G014082F01U ^ 2) = N3.frac (257084816205253963003557622260165960429001) (51830923299199166392004419872000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2073236931967966655680176794880001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49503717473750000 : Int) * (49503717473750000 : Int) * (2073236931967966655680176794880001 : Int) = (2450618043720861081939062500000000 : Int) * 45532811597440001 * 45532811597440001 := by decide +kernel
  have hBridge14 : (q11EdgeS005G014082Y * q11EdgeS005G014082Y) = N3.frac (2450618043720861081939062500000000) (2073236931967966655680176794880001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G014082Y ^ 2) = (q11EdgeS005G014082Y * q11EdgeS005G014082Y) := pow_two q11EdgeS005G014082Y
  have hBridge16 : (q11EdgeS005G014082Y ^ 2) = N3.frac (2450618043720861081939062500000000) (2073236931967966655680176794880001) := hBridge15.trans hBridge14
  have hInt17 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2073236931967966655680176794880001 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((257084816205253963003557622260165960429001 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 51830923299199166392004419872000025000000) * (51830923299199166392004419872000025000000 : Int) = (318350267298275490052034184760165960429001 : Int) * 51830923299199166392004419872000025000000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082F01U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (318350267298275490052034184760165960429001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082F01LogArgument = N3.frac (318350267298275490052034184760165960429001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (318350267298275490052034184760165960429001 : Int) * 51830923299199166392004419872000025000000 = (318350267298275490052034184760165960429001 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082F01U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082F01AtanArgument_exact : q11EdgeS005G014082F01U / q11EdgeS005G014082Y = q11EdgeS005G014082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G014082F01U = N3.frac (507035320471122566749) (227664057987200005000) := by simp only [q11EdgeS005G014082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (507035320471122566749 : Int) * 45532811597440001 * (247518587368750000000 : Int) = (507035320471122566749 : Int) * 227664057987200005000 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F01U / q11EdgeS005G014082Y) = N3.frac (507035320471122566749) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082F01AtanArgument = N3.frac (507035320471122566749) (247518587368750000000) := by simp only [q11EdgeS005G014082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (507035320471122566749 : Int) * 247518587368750000000 = (507035320471122566749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082F01U / q11EdgeS005G014082Y) = q11EdgeS005G014082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082F01LogK : Int := 3
def q11EdgeS005G014082F01LogDown : Rat := ((844162611621 : Rat) / 1099511627776)
def q11EdgeS005G014082F01LogUp : Rat := ((422081305811 : Rat) / 549755813888)
def q11EdgeS005G014082F01LogY : Rat := ((-255349016155 : Rat) / 1943674239397)
theorem q11EdgeS005G014082F01LogK_exact : logRed q11EdgeS005G014082F01LogArgument = q11EdgeS005G014082F01LogK := by
  have hBridge1 : q11EdgeS005G014082F01LogArgument = N3.frac (318350267298275490052034184760165960429001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830923299199166392004419872000025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-2215816738466812028738675221793344428999 : Int) * 318350267298275490052034184760165960429001 + (13609748892622982616808805114665026369097 : Int) * 51830923299199166392004419872000025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082F01LogArgument.num = (318350267298275490052034184760165960429001 : Int) ∧ q11EdgeS005G014082F01LogArgument.den = (51830923299199166392004419872000025000000 : Nat) := N3.canonical hInt2 (-2215816738466812028738675221793344428999) (13609748892622982616808805114665026369097) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 318350267298275490052034184760165960429001 := by decide +kernel
  have hInt6 : (318350267298275490052034184760165960429001 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 318350267298275490052034184760165960429001 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 51830923299199166392004419872000025000000 := by decide +kernel
  have hInt9 : (51830923299199166392004419872000025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 51830923299199166392004419872000025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (207323693196796665568017679488000100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (318350267298275490052034184760165960429001 : Int) * 1 * (207323693196796665568017679488000100000000 : Int) = (318350267298275490052034184760165960429001 : Int) * 51830923299199166392004419872000025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F01LogArgument / pow2z (2 : Int)) = N3.frac (318350267298275490052034184760165960429001) (207323693196796665568017679488000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (207323693196796665568017679488000100000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 207323693196796665568017679488000100000000 < (318350267298275490052034184760165960429001 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G014082F01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 135 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082F01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 318350267298275490052034184760165960429001 : Int) - (Nat.log2 51830923299199166392004419872000025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G014082F01LogArgument (2) he hBridge42
theorem q11EdgeS005G014082F01LogDown_exact : rdn (q11EdgeS005G014082F01LogArgument / pow2z q11EdgeS005G014082F01LogK) = q11EdgeS005G014082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G014082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G014082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F01LogArgument = N3.frac (318350267298275490052034184760165960429001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (414647386393593331136035358976000200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (318350267298275490052034184760165960429001 : Int) * 1 * (414647386393593331136035358976000200000000 : Int) = (318350267298275490052034184760165960429001 : Int) * 51830923299199166392004419872000025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F01LogArgument / pow2z q11EdgeS005G014082F01LogK) = N3.frac (318350267298275490052034184760165960429001) (414647386393593331136035358976000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (414647386393593331136035358976000200000000 : Nat) := by decide +kernel
  have hInt17 : (844162611621 : Int) * 414647386393593331136035358976000200000000 ≤ (318350267298275490052034184760165960429001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (318350267298275490052034184760165960429001 : Int) * 1099511627776 < ((844162611621 : Int)+1) * 414647386393593331136035358976000200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082F01LogArgument / pow2z q11EdgeS005G014082F01LogK)) = N3.frac (844162611621) 1099511627776 := root129_rdn_cert (844162611621 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082F01LogDown = N3.frac (844162611621) (1099511627776) := by simp only [q11EdgeS005G014082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (844162611621 : Int) * 1099511627776 = (844162611621 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082F01LogArgument / pow2z q11EdgeS005G014082F01LogK)) = q11EdgeS005G014082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082F01LogUp_exact : rup (q11EdgeS005G014082F01LogArgument / pow2z q11EdgeS005G014082F01LogK) = q11EdgeS005G014082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G014082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G014082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F01LogArgument = N3.frac (318350267298275490052034184760165960429001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (414647386393593331136035358976000200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (318350267298275490052034184760165960429001 : Int) * 1 * (414647386393593331136035358976000200000000 : Int) = (318350267298275490052034184760165960429001 : Int) * 51830923299199166392004419872000025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F01LogArgument / pow2z q11EdgeS005G014082F01LogK) = N3.frac (318350267298275490052034184760165960429001) (414647386393593331136035358976000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (414647386393593331136035358976000200000000 : Nat) := by decide +kernel
  have hInt17 : ((844162611622 : Int)-1) * 414647386393593331136035358976000200000000 < (318350267298275490052034184760165960429001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (318350267298275490052034184760165960429001 : Int) * 1099511627776 ≤ (844162611622 : Int) * 414647386393593331136035358976000200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082F01LogArgument / pow2z q11EdgeS005G014082F01LogK)) = N3.frac (844162611622) 1099511627776 := root129_rup_cert (844162611622 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082F01LogUp = N3.frac (422081305811) (549755813888) := by simp only [q11EdgeS005G014082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (844162611622 : Int) * 549755813888 = (422081305811 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082F01LogArgument / pow2z q11EdgeS005G014082F01LogK)) = q11EdgeS005G014082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082F01LogY_exact : logCoordinate q11EdgeS005G014082F01LogDown = q11EdgeS005G014082F01LogY := by
  have hBridge1 : q11EdgeS005G014082F01LogDown = N3.frac (844162611621) (1099511627776) := by simp only [q11EdgeS005G014082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((844162611621 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255349016155 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082F01LogDown - (1 : Rat)) = N3.frac (-255349016155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((844162611621 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1943674239397 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082F01LogDown + (1 : Rat)) = N3.frac (1943674239397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-255349016155 : Int) * 1099511627776 * (1943674239397 : Int) = (-255349016155 : Int) * 1099511627776 * (1943674239397 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082F01LogDown - (1 : Rat)) / (q11EdgeS005G014082F01LogDown + (1 : Rat))) = N3.frac (-255349016155) (1943674239397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082F01LogDown = ((q11EdgeS005G014082F01LogDown - (1 : Rat)) / (q11EdgeS005G014082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082F01LogDown = N3.frac (-255349016155) (1943674239397) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-255349016155 : Int) * 1943674239397 = (-255349016155 : Int) * 1943674239397 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082F01LogDown = q11EdgeS005G014082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082F01LogH0 : Rat := ((536395885982319681260076719575547021390248667779756841474430883134658071400627542181730886442611266596145676379323669318872732 : Rat) / 533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957)
def q11EdgeS005G014082F01LogH1 : Rat := ((47547715442610008091632639602008907211412531356496022048360092878263145567460902369602697152448338151 : Rat) / 141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573)
def q11EdgeS005G014082F01LogH2 : Rat := ((37832701867417028182720886017362534695988649038907970715883874890977976101472 : Rat) / 186828923523926270696242582003289604879304719545506606377248905855753171907985)
def q11EdgeS005G014082F01LogH3 : Rat := ((1432192699564766843988209076070047516707606929201919 : Rat) / 9890702741631052706666630312920491892235496618322533)
def q11EdgeS005G014082F01LogH4 : Rat := ((42143393118312509195015924 : Rat) / 374009085340655140225437291)
def q11EdgeS005G014082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082F01LogP1 : Rat := ((65203120051326450984025 : Rat) / 3777869548895506466923609)
def q11EdgeS005G014082F01LogP2 : Rat := ((4251446864427689488005404886615520890805200625 : Rat) / 14272298328471937527657475199019468819964641584881)
def q11EdgeS005G014082F01LogP3 : Rat := ((277207600293114048107389559360670364582824138753656534193618795015625 : Rat) / 53918881247886369609305218471367851336018678079511286111760145990116355529)
def q11EdgeS005G014082F01LogP4 : Rat := ((18074800441052032761275606738653989100259122842177066962956767082188135211305460546500390625 : Rat) / 203698499576902861958035199109345514325669409738853865245517674291491437359400376038359727527784161)
def q11EdgeS005G014082F01LogP5 : Rat := ((1178533383061683977261075350179465593188303577632198838419048112266103518788083241235219456740530788664578134765625 : Rat) / 769546358707285530019061377260362757669559499088466737273500970817554811173688096748735212090054127706171528410094227157049)
def q11EdgeS005G014082F01LogP6 : Rat := ((76844053660266883690183849228759013240076644024630011224578404399558033625086013772802092616728679018897970287453064470802612343994140625 : Rat) / 2907245755023672390419941372954447977316027752769200253810343113648019989524804997428402286569381771831375934999260991220121489915580896029128869841)
theorem q11EdgeS005G014082F01LogH6_exact : hsum (q11EdgeS005G014082F01LogY ^ 2) 6 0 = q11EdgeS005G014082F01LogH6 := by
  have hBridge1 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge8 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082F01LogH5_exact : hsum (q11EdgeS005G014082F01LogY ^ 2) 5 1 = q11EdgeS005G014082F01LogH5 := by
  have hBridge1 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge8 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65203120051326450984025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3777869548895506466923609 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH6)) = q11EdgeS005G014082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F01LogY ^ 2) 5 0 q11EdgeS005G014082F01LogH6 q11EdgeS005G014082F01LogH5 q11EdgeS005G014082F01LogH6_exact hBridge32
theorem q11EdgeS005G014082F01LogH4_exact : hsum (q11EdgeS005G014082F01LogY ^ 2) 4 2 = q11EdgeS005G014082F01LogH4 := by
  have hBridge1 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge8 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F01LogH4 = N3.frac (42143393118312509195015924) (374009085340655140225437291) := by simp only [q11EdgeS005G014082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41556565037850571136159699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65203120051326450984025 : Int) * (1 : Int) * (41556565037850571136159699 : Int) = (65203120051326450984025 : Int) * 3777869548895506466923609 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH5) = N3.frac (65203120051326450984025) (41556565037850571136159699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41556565037850571136159699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (374009085340655140225437291 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41556565037850571136159699 + (65203120051326450984025 : Int) * 9) * (374009085340655140225437291 : Int) = (42143393118312509195015924 : Int) * 9 * 41556565037850571136159699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH5)) = N3.frac (42143393118312509195015924) (374009085340655140225437291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (374009085340655140225437291 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (374009085340655140225437291 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42143393118312509195015924 : Int) * 374009085340655140225437291 = (42143393118312509195015924 : Int) * 374009085340655140225437291 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH5)) = q11EdgeS005G014082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F01LogY ^ 2) 4 1 q11EdgeS005G014082F01LogH5 q11EdgeS005G014082F01LogH4 q11EdgeS005G014082F01LogH5_exact hBridge32
theorem q11EdgeS005G014082F01LogH3_exact : hsum (q11EdgeS005G014082F01LogY ^ 2) 3 3 = q11EdgeS005G014082F01LogH3 := by
  have hBridge1 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge8 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F01LogH3 = N3.frac (1432192699564766843988209076070047516707606929201919) (9890702741631052706666630312920491892235496618322533) := by simp only [q11EdgeS005G014082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F01LogH4 = N3.frac (42143393118312509195015924) (374009085340655140225437291) := by simp only [q11EdgeS005G014082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (374009085340655140225437291 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1412957534518721815238090044702927413176499516903219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65203120051326450984025 : Int) * (42143393118312509195015924 : Int) * (1412957534518721815238090044702927413176499516903219 : Int) = (2747880720863575535731290195302871933015344614100 : Int) * 3777869548895506466923609 * 374009085340655140225437291 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH4) = N3.frac (2747880720863575535731290195302871933015344614100) (1412957534518721815238090044702927413176499516903219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1412957534518721815238090044702927413176499516903219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9890702741631052706666630312920491892235496618322533 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1412957534518721815238090044702927413176499516903219 + (2747880720863575535731290195302871933015344614100 : Int) * 7) * (9890702741631052706666630312920491892235496618322533 : Int) = (1432192699564766843988209076070047516707606929201919 : Int) * 7 * 1412957534518721815238090044702927413176499516903219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH4)) = N3.frac (1432192699564766843988209076070047516707606929201919) (9890702741631052706666630312920491892235496618322533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9890702741631052706666630312920491892235496618322533 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9890702741631052706666630312920491892235496618322533 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1432192699564766843988209076070047516707606929201919 : Int) * 9890702741631052706666630312920491892235496618322533 = (1432192699564766843988209076070047516707606929201919 : Int) * 9890702741631052706666630312920491892235496618322533 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH4)) = q11EdgeS005G014082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F01LogY ^ 2) 3 2 q11EdgeS005G014082F01LogH4 q11EdgeS005G014082F01LogH3 q11EdgeS005G014082F01LogH4_exact hBridge32
theorem q11EdgeS005G014082F01LogH2_exact : hsum (q11EdgeS005G014082F01LogY ^ 2) 2 4 = q11EdgeS005G014082F01LogH2 := by
  have hBridge1 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge8 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F01LogH2 = N3.frac (37832701867417028182720886017362534695988649038907970715883874890977976101472) (186828923523926270696242582003289604879304719545506606377248905855753171907985) := by simp only [q11EdgeS005G014082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F01LogH3 = N3.frac (1432192699564766843988209076070047516707606929201919) (9890702741631052706666630312920491892235496618322533) := by simp only [q11EdgeS005G014082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9890702741631052706666630312920491892235496618322533 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37365784704785254139248516400657920975860943909101321275449781171150634381597 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65203120051326450984025 : Int) * (1432192699564766843988209076070047516707606929201919 : Int) * (37365784704785254139248516400657920975860943909101321275449781171150634381597 : Int) = (93383432526354808694473923340922744025541025961329888086818743965468343975 : Int) * 3777869548895506466923609 * 9890702741631052706666630312920491892235496618322533 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH3) = N3.frac (93383432526354808694473923340922744025541025961329888086818743965468343975) (37365784704785254139248516400657920975860943909101321275449781171150634381597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37365784704785254139248516400657920975860943909101321275449781171150634381597 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (186828923523926270696242582003289604879304719545506606377248905855753171907985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37365784704785254139248516400657920975860943909101321275449781171150634381597 + (93383432526354808694473923340922744025541025961329888086818743965468343975 : Int) * 5) * (186828923523926270696242582003289604879304719545506606377248905855753171907985 : Int) = (37832701867417028182720886017362534695988649038907970715883874890977976101472 : Int) * 5 * 37365784704785254139248516400657920975860943909101321275449781171150634381597 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH3)) = N3.frac (37832701867417028182720886017362534695988649038907970715883874890977976101472) (186828923523926270696242582003289604879304719545506606377248905855753171907985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186828923523926270696242582003289604879304719545506606377248905855753171907985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (186828923523926270696242582003289604879304719545506606377248905855753171907985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37832701867417028182720886017362534695988649038907970715883874890977976101472 : Int) * 186828923523926270696242582003289604879304719545506606377248905855753171907985 = (37832701867417028182720886017362534695988649038907970715883874890977976101472 : Int) * 186828923523926270696242582003289604879304719545506606377248905855753171907985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH3)) = q11EdgeS005G014082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F01LogY ^ 2) 2 3 q11EdgeS005G014082F01LogH3 q11EdgeS005G014082F01LogH2 q11EdgeS005G014082F01LogH3_exact hBridge32
theorem q11EdgeS005G014082F01LogH1_exact : hsum (q11EdgeS005G014082F01LogY ^ 2) 1 5 = q11EdgeS005G014082F01LogH1 := by
  have hBridge1 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge8 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F01LogH1 = N3.frac (47547715442610008091632639602008907211412531356496022048360092878263145567460902369602697152448338151) (141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573) := by simp only [q11EdgeS005G014082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F01LogH2 = N3.frac (37832701867417028182720886017362534695988649038907970715883874890977976101472) (186828923523926270696242582003289604879304719545506606377248905855753171907985) := by simp only [q11EdgeS005G014082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (186828923523926270696242582003289604879304719545506606377248905855753171907985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65203120051326450984025 : Int) * (37832701867417028182720886017362534695988649038907970715883874890977976101472 : Int) * (141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 : Int) = (493362040345446979326508607750093402182897706820779176645510116928623537439415504741600093530196960 : Int) * 3777869548895506466923609 * 186828923523926270696242582003289604879304719545506606377248905855753171907985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH2) = N3.frac (493362040345446979326508607750093402182897706820779176645510116928623537439415504741600093530196960) (141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 + (493362040345446979326508607750093402182897706820779176645510116928623537439415504741600093530196960 : Int) * 3) * (141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 : Int) = (47547715442610008091632639602008907211412531356496022048360092878263145567460902369602697152448338151 : Int) * 3 * 141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH2)) = N3.frac (47547715442610008091632639602008907211412531356496022048360092878263145567460902369602697152448338151) (141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47547715442610008091632639602008907211412531356496022048360092878263145567460902369602697152448338151 : Int) * 141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 = (47547715442610008091632639602008907211412531356496022048360092878263145567460902369602697152448338151 : Int) * 141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH2)) = q11EdgeS005G014082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F01LogY ^ 2) 1 4 q11EdgeS005G014082F01LogH2 q11EdgeS005G014082F01LogH1 q11EdgeS005G014082F01LogH2_exact hBridge32
theorem q11EdgeS005G014082F01LogH0_exact : hsum (q11EdgeS005G014082F01LogY ^ 2) 0 6 = q11EdgeS005G014082F01LogH0 := by
  have hBridge1 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge8 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F01LogH0 = N3.frac (536395885982319681260076719575547021390248667779756841474430883134658071400627542181730886442611266596145676379323669318872732) (533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957) := by simp only [q11EdgeS005G014082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F01LogH1 = N3.frac (47547715442610008091632639602008907211412531356496022048360092878263145567460902369602697152448338151) (141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573) := by simp only [q11EdgeS005G014082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65203120051326450984025 : Int) * (47547715442610008091632639602008907211412531356496022048360092878263145567460902369602697152448338151 : Int) * (533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 : Int) = (3100259398170808956867185134115630325243934911449392543894710358092587257261691134857384464203756095768807191128369899037775 : Int) * 3777869548895506466923609 * 141163060206793683336918392982776441427688900949025728615143748284003566090064460594583291176754423573 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH1) = N3.frac (3100259398170808956867185134115630325243934911449392543894710358092587257261691134857384464203756095768807191128369899037775) (533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 + (3100259398170808956867185134115630325243934911449392543894710358092587257261691134857384464203756095768807191128369899037775 : Int) * 1) * (533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 : Int) = (536395885982319681260076719575547021390248667779756841474430883134658071400627542181730886442611266596145676379323669318872732 : Int) * 1 * 533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH1)) = N3.frac (536395885982319681260076719575547021390248667779756841474430883134658071400627542181730886442611266596145676379323669318872732) (533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (536395885982319681260076719575547021390248667779756841474430883134658071400627542181730886442611266596145676379323669318872732 : Int) * 533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 = (536395885982319681260076719575547021390248667779756841474430883134658071400627542181730886442611266596145676379323669318872732 : Int) * 533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082F01LogY ^ 2) * q11EdgeS005G014082F01LogH1)) = q11EdgeS005G014082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F01LogY ^ 2) 0 5 q11EdgeS005G014082F01LogH1 q11EdgeS005G014082F01LogH0 q11EdgeS005G014082F01LogH1_exact hBridge32
theorem q11EdgeS005G014082F01LogP0_exact : (q11EdgeS005G014082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082F01LogP0 := by
  have hBridge1 : q11EdgeS005G014082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082F01LogP1_exact : (q11EdgeS005G014082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082F01LogP1 := by
  have hBridge1 : q11EdgeS005G014082F01LogP1 = N3.frac (65203120051326450984025) (3777869548895506466923609) := by simp only [q11EdgeS005G014082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge10 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (65203120051326450984025 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1 * 3777869548895506466923609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F01LogP0 * (q11EdgeS005G014082F01LogY ^ 2)) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (65203120051326450984025 : Int) * 3777869548895506466923609 = (65203120051326450984025 : Int) * 3777869548895506466923609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F01LogP0 * (q11EdgeS005G014082F01LogY ^ 2)) = q11EdgeS005G014082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F01LogY ^ 2) 0 q11EdgeS005G014082F01LogP0 q11EdgeS005G014082F01LogP1 q11EdgeS005G014082F01LogP0_exact hBridge19
theorem q11EdgeS005G014082F01LogP2_exact : (q11EdgeS005G014082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082F01LogP2 := by
  have hBridge1 : q11EdgeS005G014082F01LogP2 = N3.frac (4251446864427689488005404886615520890805200625) (14272298328471937527657475199019468819964641584881) := by simp only [q11EdgeS005G014082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F01LogP1 = N3.frac (65203120051326450984025) (3777869548895506466923609) := by simp only [q11EdgeS005G014082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge10 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge9.trans hBridge8
  have hInt11 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14272298328471937527657475199019468819964641584881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65203120051326450984025 : Int) * (65203120051326450984025 : Int) * (14272298328471937527657475199019468819964641584881 : Int) = (4251446864427689488005404886615520890805200625 : Int) * 3777869548895506466923609 * 3777869548895506466923609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F01LogP1 * (q11EdgeS005G014082F01LogY ^ 2)) = N3.frac (4251446864427689488005404886615520890805200625) (14272298328471937527657475199019468819964641584881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14272298328471937527657475199019468819964641584881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14272298328471937527657475199019468819964641584881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4251446864427689488005404886615520890805200625 : Int) * 14272298328471937527657475199019468819964641584881 = (4251446864427689488005404886615520890805200625 : Int) * 14272298328471937527657475199019468819964641584881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F01LogP1 * (q11EdgeS005G014082F01LogY ^ 2)) = q11EdgeS005G014082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F01LogY ^ 2) 1 q11EdgeS005G014082F01LogP1 q11EdgeS005G014082F01LogP2 q11EdgeS005G014082F01LogP1_exact hBridge19
theorem q11EdgeS005G014082F01LogP3_exact : (q11EdgeS005G014082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082F01LogP3 := by
  have hBridge1 : q11EdgeS005G014082F01LogP3 = N3.frac (277207600293114048107389559360670364582824138753656534193618795015625) (53918881247886369609305218471367851336018678079511286111760145990116355529) := by simp only [q11EdgeS005G014082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F01LogP2 = N3.frac (4251446864427689488005404886615520890805200625) (14272298328471937527657475199019468819964641584881) := by simp only [q11EdgeS005G014082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge10 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge9.trans hBridge8
  have hInt11 : (14272298328471937527657475199019468819964641584881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (53918881247886369609305218471367851336018678079511286111760145990116355529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4251446864427689488005404886615520890805200625 : Int) * (65203120051326450984025 : Int) * (53918881247886369609305218471367851336018678079511286111760145990116355529 : Int) = (277207600293114048107389559360670364582824138753656534193618795015625 : Int) * 14272298328471937527657475199019468819964641584881 * 3777869548895506466923609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F01LogP2 * (q11EdgeS005G014082F01LogY ^ 2)) = N3.frac (277207600293114048107389559360670364582824138753656534193618795015625) (53918881247886369609305218471367851336018678079511286111760145990116355529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53918881247886369609305218471367851336018678079511286111760145990116355529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (53918881247886369609305218471367851336018678079511286111760145990116355529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (277207600293114048107389559360670364582824138753656534193618795015625 : Int) * 53918881247886369609305218471367851336018678079511286111760145990116355529 = (277207600293114048107389559360670364582824138753656534193618795015625 : Int) * 53918881247886369609305218471367851336018678079511286111760145990116355529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F01LogP2 * (q11EdgeS005G014082F01LogY ^ 2)) = q11EdgeS005G014082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F01LogY ^ 2) 2 q11EdgeS005G014082F01LogP2 q11EdgeS005G014082F01LogP3 q11EdgeS005G014082F01LogP2_exact hBridge19
theorem q11EdgeS005G014082F01LogP4_exact : (q11EdgeS005G014082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082F01LogP4 := by
  have hBridge1 : q11EdgeS005G014082F01LogP4 = N3.frac (18074800441052032761275606738653989100259122842177066962956767082188135211305460546500390625) (203698499576902861958035199109345514325669409738853865245517674291491437359400376038359727527784161) := by simp only [q11EdgeS005G014082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F01LogP3 = N3.frac (277207600293114048107389559360670364582824138753656534193618795015625) (53918881247886369609305218471367851336018678079511286111760145990116355529) := by simp only [q11EdgeS005G014082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge10 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge9.trans hBridge8
  have hInt11 : (53918881247886369609305218471367851336018678079511286111760145990116355529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (203698499576902861958035199109345514325669409738853865245517674291491437359400376038359727527784161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (277207600293114048107389559360670364582824138753656534193618795015625 : Int) * (65203120051326450984025 : Int) * (203698499576902861958035199109345514325669409738853865245517674291491437359400376038359727527784161 : Int) = (18074800441052032761275606738653989100259122842177066962956767082188135211305460546500390625 : Int) * 53918881247886369609305218471367851336018678079511286111760145990116355529 * 3777869548895506466923609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F01LogP3 * (q11EdgeS005G014082F01LogY ^ 2)) = N3.frac (18074800441052032761275606738653989100259122842177066962956767082188135211305460546500390625) (203698499576902861958035199109345514325669409738853865245517674291491437359400376038359727527784161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (203698499576902861958035199109345514325669409738853865245517674291491437359400376038359727527784161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (203698499576902861958035199109345514325669409738853865245517674291491437359400376038359727527784161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18074800441052032761275606738653989100259122842177066962956767082188135211305460546500390625 : Int) * 203698499576902861958035199109345514325669409738853865245517674291491437359400376038359727527784161 = (18074800441052032761275606738653989100259122842177066962956767082188135211305460546500390625 : Int) * 203698499576902861958035199109345514325669409738853865245517674291491437359400376038359727527784161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F01LogP3 * (q11EdgeS005G014082F01LogY ^ 2)) = q11EdgeS005G014082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F01LogY ^ 2) 3 q11EdgeS005G014082F01LogP3 q11EdgeS005G014082F01LogP4 q11EdgeS005G014082F01LogP3_exact hBridge19
theorem q11EdgeS005G014082F01LogP5_exact : (q11EdgeS005G014082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082F01LogP5 := by
  have hBridge1 : q11EdgeS005G014082F01LogP5 = N3.frac (1178533383061683977261075350179465593188303577632198838419048112266103518788083241235219456740530788664578134765625) (769546358707285530019061377260362757669559499088466737273500970817554811173688096748735212090054127706171528410094227157049) := by simp only [q11EdgeS005G014082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F01LogP4 = N3.frac (18074800441052032761275606738653989100259122842177066962956767082188135211305460546500390625) (203698499576902861958035199109345514325669409738853865245517674291491437359400376038359727527784161) := by simp only [q11EdgeS005G014082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge10 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge9.trans hBridge8
  have hInt11 : (203698499576902861958035199109345514325669409738853865245517674291491437359400376038359727527784161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (769546358707285530019061377260362757669559499088466737273500970817554811173688096748735212090054127706171528410094227157049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18074800441052032761275606738653989100259122842177066962956767082188135211305460546500390625 : Int) * (65203120051326450984025 : Int) * (769546358707285530019061377260362757669559499088466737273500970817554811173688096748735212090054127706171528410094227157049 : Int) = (1178533383061683977261075350179465593188303577632198838419048112266103518788083241235219456740530788664578134765625 : Int) * 203698499576902861958035199109345514325669409738853865245517674291491437359400376038359727527784161 * 3777869548895506466923609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F01LogP4 * (q11EdgeS005G014082F01LogY ^ 2)) = N3.frac (1178533383061683977261075350179465593188303577632198838419048112266103518788083241235219456740530788664578134765625) (769546358707285530019061377260362757669559499088466737273500970817554811173688096748735212090054127706171528410094227157049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (769546358707285530019061377260362757669559499088466737273500970817554811173688096748735212090054127706171528410094227157049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (769546358707285530019061377260362757669559499088466737273500970817554811173688096748735212090054127706171528410094227157049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1178533383061683977261075350179465593188303577632198838419048112266103518788083241235219456740530788664578134765625 : Int) * 769546358707285530019061377260362757669559499088466737273500970817554811173688096748735212090054127706171528410094227157049 = (1178533383061683977261075350179465593188303577632198838419048112266103518788083241235219456740530788664578134765625 : Int) * 769546358707285530019061377260362757669559499088466737273500970817554811173688096748735212090054127706171528410094227157049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F01LogP4 * (q11EdgeS005G014082F01LogY ^ 2)) = q11EdgeS005G014082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F01LogY ^ 2) 4 q11EdgeS005G014082F01LogP4 q11EdgeS005G014082F01LogP5 q11EdgeS005G014082F01LogP4_exact hBridge19
theorem q11EdgeS005G014082F01LogP6_exact : (q11EdgeS005G014082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082F01LogP6 := by
  have hBridge1 : q11EdgeS005G014082F01LogP6 = N3.frac (76844053660266883690183849228759013240076644024630011224578404399558033625086013772802092616728679018897970287453064470802612343994140625) (2907245755023672390419941372954447977316027752769200253810343113648019989524804997428402286569381771831375934999260991220121489915580896029128869841) := by simp only [q11EdgeS005G014082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F01LogP5 = N3.frac (1178533383061683977261075350179465593188303577632198838419048112266103518788083241235219456740530788664578134765625) (769546358707285530019061377260362757669559499088466737273500970817554811173688096748735212090054127706171528410094227157049) := by simp only [q11EdgeS005G014082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge10 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge9.trans hBridge8
  have hInt11 : (769546358707285530019061377260362757669559499088466737273500970817554811173688096748735212090054127706171528410094227157049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2907245755023672390419941372954447977316027752769200253810343113648019989524804997428402286569381771831375934999260991220121489915580896029128869841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1178533383061683977261075350179465593188303577632198838419048112266103518788083241235219456740530788664578134765625 : Int) * (65203120051326450984025 : Int) * (2907245755023672390419941372954447977316027752769200253810343113648019989524804997428402286569381771831375934999260991220121489915580896029128869841 : Int) = (76844053660266883690183849228759013240076644024630011224578404399558033625086013772802092616728679018897970287453064470802612343994140625 : Int) * 769546358707285530019061377260362757669559499088466737273500970817554811173688096748735212090054127706171528410094227157049 * 3777869548895506466923609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F01LogP5 * (q11EdgeS005G014082F01LogY ^ 2)) = N3.frac (76844053660266883690183849228759013240076644024630011224578404399558033625086013772802092616728679018897970287453064470802612343994140625) (2907245755023672390419941372954447977316027752769200253810343113648019989524804997428402286569381771831375934999260991220121489915580896029128869841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2907245755023672390419941372954447977316027752769200253810343113648019989524804997428402286569381771831375934999260991220121489915580896029128869841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2907245755023672390419941372954447977316027752769200253810343113648019989524804997428402286569381771831375934999260991220121489915580896029128869841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76844053660266883690183849228759013240076644024630011224578404399558033625086013772802092616728679018897970287453064470802612343994140625 : Int) * 2907245755023672390419941372954447977316027752769200253810343113648019989524804997428402286569381771831375934999260991220121489915580896029128869841 = (76844053660266883690183849228759013240076644024630011224578404399558033625086013772802092616728679018897970287453064470802612343994140625 : Int) * 2907245755023672390419941372954447977316027752769200253810343113648019989524804997428402286569381771831375934999260991220121489915580896029128869841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F01LogP5 * (q11EdgeS005G014082F01LogY ^ 2)) = q11EdgeS005G014082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F01LogY ^ 2) 5 q11EdgeS005G014082F01LogP5 q11EdgeS005G014082F01LogP6 q11EdgeS005G014082F01LogP5_exact hBridge19
def q11EdgeS005G014082F01LogPositive : QI := ⟨((498948838437 : Rat) / 274877906944), ((997897676883 : Rat) / 549755813888)⟩
theorem q11EdgeS005G014082F01LogPositive_exact : logPos q11EdgeS005G014082F01LogArgument q11EdgeS005G014082F01LogK = q11EdgeS005G014082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082F01LogArgument q11EdgeS005G014082F01LogK q11EdgeS005G014082F01LogDown q11EdgeS005G014082F01LogUp q11EdgeS005G014082F01LogY q11EdgeS005G014082F01LogH0 q11EdgeS005G014082F01LogP6 q11EdgeS005G014082F01LogPositive
    q11EdgeS005G014082F01LogDown_exact q11EdgeS005G014082F01LogUp_exact q11EdgeS005G014082F01LogY_exact q11EdgeS005G014082F01LogH0_exact q11EdgeS005G014082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F01LogDown = N3.frac (844162611621) (1099511627776) := by simp only [q11EdgeS005G014082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082F01LogUp = N3.frac (422081305811) (549755813888) := by simp only [q11EdgeS005G014082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082F01LogY = N3.frac (-255349016155) (1943674239397) := by simp only [q11EdgeS005G014082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082F01LogH0 = N3.frac (536395885982319681260076719575547021390248667779756841474430883134658071400627542181730886442611266596145676379323669318872732) (533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957) := by simp only [q11EdgeS005G014082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082F01LogP6 = N3.frac (76844053660266883690183849228759013240076644024630011224578404399558033625086013772802092616728679018897970287453064470802612343994140625) (2907245755023672390419941372954447977316027752769200253810343113648019989524804997428402286569381771831375934999260991220121489915580896029128869841) := by simp only [q11EdgeS005G014082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (844162611621 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1943674239397 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-255349016155 : Int) * 1 < (0 : Int) * 1943674239397 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G014082F01LogY) = N3.frac (255349016155) (1943674239397) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-255349016155) (1943674239397))
  have hInt18 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-255349016155 : Int) * (536395885982319681260076719575547021390248667779756841474430883134658071400627542181730886442611266596145676379323669318872732 : Int) * (1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929 : Int) = (-136968161755174886334453781023435761107940737628360357695626225596982720914479985745700744068096814794444214178517321544878711089856985460 : Int) * 1943674239397 * 533295626584148872303209534441431391065004732868307448930536172776565484143365851046873501978407510500376869188195299419834957 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogH0) = N3.frac (-136968161755174886334453781023435761107940737628360357695626225596982720914479985745700744068096814794444214178517321544878711089856985460) (1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-136968161755174886334453781023435761107940737628360357695626225596982720914479985745700744068096814794444214178517321544878711089856985460 : Int) * (1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929 : Int) = (-273936323510349772668907562046871522215881475256720715391252451193965441828959971491401488136193629588888428357034643089757422179713970920 : Int) * 1 * 1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogH0)) = N3.frac (-273936323510349772668907562046871522215881475256720715391252451193965441828959971491401488136193629588888428357034643089757422179713970920) (1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2907245755023672390419941372954447977316027752769200253810343113648019989524804997428402286569381771831375934999260991220121489915580896029128869841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5650738681635793425179188377498568579037735351861018463812798002511411983114677260841394355312678743832865820199658318866861931913601103828840793644699887325877 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (255349016155 : Int) * (76844053660266883690183849228759013240076644024630011224578404399558033625086013772802092616728679018897970287453064470802612343994140625 : Int) * (5650738681635793425179188377498568579037735351861018463812798002511411983114677260841394355312678743832865820199658318866861931913601103828840793644699887325877 : Int) = (19622053499511175365016261731634469562442189868483432954082702318086867402992121744135794047206857682048387365227562553359232785242762231678466796875 : Int) * 1943674239397 * 2907245755023672390419941372954447977316027752769200253810343113648019989524804997428402286569381771831375934999260991220121489915580896029128869841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G014082F01LogY) * q11EdgeS005G014082F01LogP6) = N3.frac (19622053499511175365016261731634469562442189868483432954082702318086867402992121744135794047206857682048387365227562553359232785242762231678466796875) (5650738681635793425179188377498568579037735351861018463812798002511411983114677260841394355312678743832865820199658318866861931913601103828840793644699887325877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1943674239397 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-255349016155 : Int) * (-255349016155 : Int) * (3777869548895506466923609 : Int) = (65203120051326450984025 : Int) * 1943674239397 * 1943674239397 := by decide +kernel
  have hBridge37 : (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) = N3.frac (65203120051326450984025) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G014082F01LogY ^ 2) = (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogY) := pow_two q11EdgeS005G014082F01LogY
  have hBridge39 : (q11EdgeS005G014082F01LogY ^ 2) = N3.frac (65203120051326450984025) (3777869548895506466923609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3777869548895506466923609 - (65203120051326450984025 : Int) * 1) * (3777869548895506466923609 : Int) = (3712666428844180015939584 : Int) * 1 * 3777869548895506466923609 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G014082F01LogY ^ 2)) = N3.frac (3712666428844180015939584) (3777869548895506466923609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5650738681635793425179188377498568579037735351861018463812798002511411983114677260841394355312678743832865820199658318866861931913601103828840793644699887325877 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3777869548895506466923609 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5553211282166669040253009819051121068179451959453915159503823634684952959816636488190376101728977880955001034455277664055581114345527276005459779155162984087552 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3712666428844180015939584 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (19622053499511175365016261731634469562442189868483432954082702318086867402992121744135794047206857682048387365227562553359232785242762231678466796875 : Int) * 3777869548895506466923609 * (5553211282166669040253009819051121068179451959453915159503823634684952959816636488190376101728977880955001034455277664055581114345527276005459779155162984087552 : Int) = (19622053499511175365016261731634469562442189868483432954082702318086867402992121744135794047206857682048387365227562553359232785242762231678466796875 : Int) * 5650738681635793425179188377498568579037735351861018463812798002511411983114677260841394355312678743832865820199658318866861931913601103828840793644699887325877 * (3712666428844180015939584 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G014082F01LogY) * q11EdgeS005G014082F01LogP6) / ((1 : Rat) - (q11EdgeS005G014082F01LogY ^ 2))) = N3.frac (19622053499511175365016261731634469562442189868483432954082702318086867402992121744135794047206857682048387365227562553359232785242762231678466796875) (5553211282166669040253009819051121068179451959453915159503823634684952959816636488190376101728977880955001034455277664055581114345527276005459779155162984087552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5553211282166669040253009819051121068179451959453915159503823634684952959816636488190376101728977880955001034455277664055581114345527276005459779155162984087552 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2776605641083334520126504909525560534089725979726957579751911817342476479908318244095188050864488940477500517227638832027790557172763638002729889577581492043776 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (19622053499511175365016261731634469562442189868483432954082702318086867402992121744135794047206857682048387365227562553359232785242762231678466796875 : Int) * (2776605641083334520126504909525560534089725979726957579751911817342476479908318244095188050864488940477500517227638832027790557172763638002729889577581492043776 : Int) = (19622053499511175365016261731634469562442189868483432954082702318086867402992121744135794047206857682048387365227562553359232785242762231678466796875 : Int) * 1 * 5553211282166669040253009819051121068179451959453915159503823634684952959816636488190376101728977880955001034455277664055581114345527276005459779155162984087552 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G014082F01LogY) * q11EdgeS005G014082F01LogP6) / ((1 : Rat) - (q11EdgeS005G014082F01LogY ^ 2)))) = N3.frac (19622053499511175365016261731634469562442189868483432954082702318086867402992121744135794047206857682048387365227562553359232785242762231678466796875) (2776605641083334520126504909525560534089725979726957579751911817342476479908318244095188050864488940477500517227638832027790557172763638002729889577581492043776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G014082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G014082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G014082F01LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G014082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((422081305811 : Int) * 1099511627776 - (844162611621 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G014082F01LogUp - q11EdgeS005G014082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (844162611621 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (844162611621 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (844162611621 : Int) = (1 : Int) * 1099511627776 * (844162611621 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082F01LogUp - q11EdgeS005G014082F01LogDown) / q11EdgeS005G014082F01LogDown) = N3.frac (1) (844162611621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2776605641083334520126504909525560534089725979726957579751911817342476479908318244095188050864488940477500517227638832027790557172763638002729889577581492043776 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (13089712307964291309167808859191928232137279618712800018830441424614531976710643150734457954075447862251073866930297350988155483814457150584298050865741319634944 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-273936323510349772668907562046871522215881475256720715391252451193965441828959971491401488136193629588888428357034643089757422179713970920 : Int) * 2776605641083334520126504909525560534089725979726957579751911817342476479908318244095188050864488940477500517227638832027790557172763638002729889577581492043776 - (19622053499511175365016261731634469562442189868483432954082702318086867402992121744135794047206857682048387365227562553359232785242762231678466796875 : Int) * 1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929) * (13089712307964291309167808859191928232137279618712800018830441424614531976710643150734457954075447862251073866930297350988155483814457150584298050865741319634944 : Int) = (-3459299972670307644976209742988751218659486297727237911269018030313984827385435579006103259432962575888345070218960593428313092237583823851964804902605069501245 : Int) * 1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929 * 2776605641083334520126504909525560534089725979726957579751911817342476479908318244095188050864488940477500517227638832027790557172763638002729889577581492043776 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F01LogY) * q11EdgeS005G014082F01LogP6) / ((1 : Rat) - (q11EdgeS005G014082F01LogY ^ 2))))) = N3.frac (-3459299972670307644976209742988751218659486297727237911269018030313984827385435579006103259432962575888345070218960593428313092237583823851964804902605069501245) (13089712307964291309167808859191928232137279618712800018830441424614531976710643150734457954075447862251073866930297350988155483814457150584298050865741319634944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G014082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13089712307964291309167808859191928232137279618712800018830441424614531976710643150734457954075447862251073866930297350988155483814457150584298050865741319634944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (6241661218626161245902923993679012409275665101391220101752491676623598087649652076117733933484767848134552892174862552160337201983669829647206330712195072000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-3459299972670307644976209742988751218659486297727237911269018030313984827385435579006103259432962575888345070218960593428313092237583823851964804902605069501245 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 13089712307964291309167808859191928232137279618712800018830441424614531976710643150734457954075447862251073866930297350988155483814457150584298050865741319634944) * (6241661218626161245902923993679012409275665101391220101752491676623598087649652076117733933484767848134552892174862552160337201983669829647206330712195072000000000000000000000 : Int) = (11329646858762970717123055315538517666460967082795343539982864310252006675023280864576938281250080820406148970822056891653462205551924966279427751357121084567726980694757388447 : Int) * 13089712307964291309167808859191928232137279618712800018830441424614531976710643150734457954075447862251073866930297350988155483814457150584298050865741319634944 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F01LogY) * q11EdgeS005G014082F01LogP6) / ((1 : Rat) - (q11EdgeS005G014082F01LogY ^ 2))))) + ((q11EdgeS005G014082F01LogK : Rat) * L2.lo)) = N3.frac (11329646858762970717123055315538517666460967082795343539982864310252006675023280864576938281250080820406148970822056891653462205551924966279427751357121084567726980694757388447) (6241661218626161245902923993679012409275665101391220101752491676623598087649652076117733933484767848134552892174862552160337201983669829647206330712195072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2776605641083334520126504909525560534089725979726957579751911817342476479908318244095188050864488940477500517227638832027790557172763638002729889577581492043776 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (91627986155750039164174662014343497624960957330989600131813089972301723836974502055141205678528135035757517068512081456917088386701200054090086356060189237444608 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-273936323510349772668907562046871522215881475256720715391252451193965441828959971491401488136193629588888428357034643089757422179713970920 : Int) * 2776605641083334520126504909525560534089725979726957579751911817342476479908318244095188050864488940477500517227638832027790557172763638002729889577581492043776 + (19622053499511175365016261731634469562442189868483432954082702318086867402992121744135794047206857682048387365227562553359232785242762231678466796875 : Int) * 1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929) * (91627986155750039164174662014343497624960957330989600131813089972301723836974502055141205678528135035757517068512081456917088386701200054090086356060189237444608 : Int) = (-24215099807397097983865730626830185256328529092969480847563219637228435438704315804445242780917775624102762884517530587893172517141377403137731327027456677914965 : Int) * 1036552971374692092590556071417367634272232735942012646966809316708886295018319684637035450152754992689132302101217663450938385422247200929 * 2776605641083334520126504909525560534089725979726957579751911817342476479908318244095188050864488940477500517227638832027790557172763638002729889577581492043776 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F01LogY) * q11EdgeS005G014082F01LogP6) / ((1 : Rat) - (q11EdgeS005G014082F01LogY ^ 2))))) = N3.frac (-24215099807397097983865730626830185256328529092969480847563219637228435438704315804445242780917775624102762884517530587893172517141377403137731327027456677914965) (91627986155750039164174662014343497624960957330989600131813089972301723836974502055141205678528135035757517068512081456917088386701200054090086356060189237444608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (91627986155750039164174662014343497624960957330989600131813089972301723836974502055141205678528135035757517068512081456917088386701200054090086356060189237444608 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (844162611621 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (91627986155750039164174662014343497624960957330989600131813089972301723836974502055141205678528135035757517068512081456917088386701200054090086356060189237444608 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-24215099807397097983865730626830185256328529092969480847563219637228435438704315804445242780917775624102762884517530587893172517141377403137731327027456677914965 : Int) * 844162611621 + (1 : Int) * 91627986155750039164174662014343497624960957330989600131813089972301723836974502055141205678528135035757517068512081456917088386701200054090086356060189237444608) * (91627986155750039164174662014343497624960957330989600131813089972301723836974502055141205678528135035757517068512081456917088386701200054090086356060189237444608 : Int) = (-24215099807288554931976946128245895921588613893442273146552408560446334968146259624887177025089622307194908355959193555795236134450651250216750728077237198924117 : Int) * 91627986155750039164174662014343497624960957330989600131813089972301723836974502055141205678528135035757517068512081456917088386701200054090086356060189237444608 * 844162611621 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F01LogY) * q11EdgeS005G014082F01LogP6) / ((1 : Rat) - (q11EdgeS005G014082F01LogY ^ 2))))) + ((q11EdgeS005G014082F01LogUp - q11EdgeS005G014082F01LogDown) / q11EdgeS005G014082F01LogDown)) = N3.frac (-24215099807288554931976946128245895921588613893442273146552408560446334968146259624887177025089622307194908355959193555795236134450651250216750728077237198924117) (91627986155750039164174662014343497624960957330989600131813089972301723836974502055141205678528135035757517068512081456917088386701200054090086356060189237444608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G014082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (91627986155750039164174662014343497624960957330989600131813089972301723836974502055141205678528135035757517068512081456917088386701200054090086356060189237444608 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (43691628530383128721320467955753086864929655709738540712267441736365186613547564532824137534393374936941870245224037865122360413885688807530444314985365504000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-24215099807288554931976946128245895921588613893442273146552408560446334968146259624887177025089622307194908355959193555795236134450651250216750728077237198924117 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 91627986155750039164174662014343497624960957330989600131813089972301723836974502055141205678528135035757517068512081456917088386701200054090086356060189237444608) * (43691628530383128721320467955753086864929655709738540712267441736365186613547564532824137534393374936941870245224037865122360413885688807530444314985365504000000000000000000000 : Int) = (79307528012010082979499699563402293460511190630922491452284148932247086401804062500017756393076527442418910807519456283771571665526097101830289575910437710261589369866363284391 : Int) * 91627986155750039164174662014343497624960957330989600131813089972301723836974502055141205678528135035757517068512081456917088386701200054090086356060189237444608 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F01LogY) * q11EdgeS005G014082F01LogP6) / ((1 : Rat) - (q11EdgeS005G014082F01LogY ^ 2))))) + ((q11EdgeS005G014082F01LogUp - q11EdgeS005G014082F01LogDown) / q11EdgeS005G014082F01LogDown)) + ((q11EdgeS005G014082F01LogK : Rat) * L2.hi)) = N3.frac (79307528012010082979499699563402293460511190630922491452284148932247086401804062500017756393076527442418910807519456283771571665526097101830289575910437710261589369866363284391) (43691628530383128721320467955753086864929655709738540712267441736365186613547564532824137534393374936941870245224037865122360413885688807530444314985365504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6241661218626161245902923993679012409275665101391220101752491676623598087649652076117733933484767848134552892174862552160337201983669829647206330712195072000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1995795353748 : Int) * 6241661218626161245902923993679012409275665101391220101752491676623598087649652076117733933484767848134552892174862552160337201983669829647206330712195072000000000000000000000 ≤ (11329646858762970717123055315538517666460967082795343539982864310252006675023280864576938281250080820406148970822056891653462205551924966279427751357121084567726980694757388447 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (11329646858762970717123055315538517666460967082795343539982864310252006675023280864576938281250080820406148970822056891653462205551924966279427751357121084567726980694757388447 : Int) * 1099511627776 < ((1995795353748 : Int)+1) * 6241661218626161245902923993679012409275665101391220101752491676623598087649652076117733933484767848134552892174862552160337201983669829647206330712195072000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F01LogY) * q11EdgeS005G014082F01LogP6) / ((1 : Rat) - (q11EdgeS005G014082F01LogY ^ 2))))) + ((q11EdgeS005G014082F01LogK : Rat) * L2.lo))) = N3.frac (1995795353748) 1099511627776 := root129_rdn_cert (1995795353748 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (43691628530383128721320467955753086864929655709738540712267441736365186613547564532824137534393374936941870245224037865122360413885688807530444314985365504000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1995795353766 : Int)-1) * 43691628530383128721320467955753086864929655709738540712267441736365186613547564532824137534393374936941870245224037865122360413885688807530444314985365504000000000000000000000 < (79307528012010082979499699563402293460511190630922491452284148932247086401804062500017756393076527442418910807519456283771571665526097101830289575910437710261589369866363284391 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (79307528012010082979499699563402293460511190630922491452284148932247086401804062500017756393076527442418910807519456283771571665526097101830289575910437710261589369866363284391 : Int) * 1099511627776 ≤ (1995795353766 : Int) * 43691628530383128721320467955753086864929655709738540712267441736365186613547564532824137534393374936941870245224037865122360413885688807530444314985365504000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F01LogY) * q11EdgeS005G014082F01LogP6) / ((1 : Rat) - (q11EdgeS005G014082F01LogY ^ 2))))) + ((q11EdgeS005G014082F01LogUp - q11EdgeS005G014082F01LogDown) / q11EdgeS005G014082F01LogDown)) + ((q11EdgeS005G014082F01LogK : Rat) * L2.hi))) = N3.frac (1995795353766) 1099511627776 := root129_rup_cert (1995795353766 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G014082F01LogPositive.lo = N3.frac (498948838437) (274877906944) := by simp only [q11EdgeS005G014082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G014082F01LogPositive.hi = N3.frac (997897676883) (549755813888) := by simp only [q11EdgeS005G014082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1995795353748 : Int) * 274877906944 = (498948838437 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F01LogY) * q11EdgeS005G014082F01LogP6) / ((1 : Rat) - (q11EdgeS005G014082F01LogY ^ 2))))) + ((q11EdgeS005G014082F01LogK : Rat) * L2.lo))) = q11EdgeS005G014082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1995795353766 : Int) * 549755813888 = (997897676883 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G014082F01LogY * q11EdgeS005G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F01LogY) * q11EdgeS005G014082F01LogP6) / ((1 : Rat) - (q11EdgeS005G014082F01LogY ^ 2))))) + ((q11EdgeS005G014082F01LogUp - q11EdgeS005G014082F01LogDown) / q11EdgeS005G014082F01LogDown)) + ((q11EdgeS005G014082F01LogK : Rat) * L2.hi))) = q11EdgeS005G014082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G014082F01LogValue : QI := ⟨((498948838437 : Rat) / 274877906944), ((997897676883 : Rat) / 549755813888)⟩
theorem q11EdgeS005G014082F01LogValue_exact : logI q11EdgeS005G014082F01LogArgument = q11EdgeS005G014082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082F01LogArgument q11EdgeS005G014082F01LogK q11EdgeS005G014082F01LogPositive q11EdgeS005G014082F01LogValue q11EdgeS005G014082F01LogK_exact q11EdgeS005G014082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F01LogArgument = N3.frac (318350267298275490052034184760165960429001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830923299199166392004419872000025000000 < (318350267298275490052034184760165960429001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082F01LogPositive.lo = N3.frac (498948838437) (274877906944) := by simp only [q11EdgeS005G014082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082F01LogPositive.hi = N3.frac (997897676883) (549755813888) := by simp only [q11EdgeS005G014082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082F01LogValue.lo = N3.frac (498948838437) (274877906944) := by simp only [q11EdgeS005G014082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082F01LogValue.hi = N3.frac (997897676883) (549755813888) := by simp only [q11EdgeS005G014082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (498948838437 : Int) * 274877906944 = (498948838437 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082F01LogPositive.lo = q11EdgeS005G014082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (997897676883 : Int) * 549755813888 = (997897676883 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082F01LogPositive.hi = q11EdgeS005G014082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082F01AtanMagnitude : Rat := ((507035320471122566749 : Rat) / 247518587368750000000)
def q11EdgeS005G014082F01AtanReduced : Rat := ((247518587368750000000 : Rat) / 507035320471122566749)
def q11EdgeS005G014082F01AtanRatio : Rat := ((-11998145733622566749 : Rat) / 1261589228310995133498)
def q11EdgeS005G014082F01AtanDown : Rat := ((-10456732231 : Rat) / 1099511627776)
def q11EdgeS005G014082F01AtanUp : Rat := ((-5228366115 : Rat) / 549755813888)
def q11EdgeS005G014082F01AtanIndex : Nat := 2
theorem q11EdgeS005G014082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082F01AtanArgument = q11EdgeS005G014082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082F01AtanArgument = N3.frac (507035320471122566749) (247518587368750000000) := by simp only [q11EdgeS005G014082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 247518587368750000000 ≤ (507035320471122566749 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G014082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082F01AtanMagnitude = N3.frac (507035320471122566749) (247518587368750000000) := by simp only [q11EdgeS005G014082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (507035320471122566749 : Int) * 247518587368750000000 = (507035320471122566749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082F01AtanArgument = q11EdgeS005G014082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082F01AtanMagnitude = q11EdgeS005G014082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G014082F01AtanMagnitude = N3.frac (507035320471122566749) (247518587368750000000) := by simp only [q11EdgeS005G014082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 247518587368750000000 < (507035320471122566749 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G014082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (507035320471122566749 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (507035320471122566749 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 247518587368750000000 * (507035320471122566749 : Int) = (247518587368750000000 : Int) * 1 * (507035320471122566749 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G014082F01AtanMagnitude) = N3.frac (247518587368750000000) (507035320471122566749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G014082F01AtanReduced = N3.frac (247518587368750000000) (507035320471122566749) := by simp only [q11EdgeS005G014082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (507035320471122566749 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (507035320471122566749 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (247518587368750000000 : Int) * 507035320471122566749 = (247518587368750000000 : Int) * 507035320471122566749 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G014082F01AtanMagnitude) = q11EdgeS005G014082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G014082F01AtanIndex_exact : atIdx q11EdgeS005G014082F01AtanReduced = q11EdgeS005G014082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G014082F01AtanReduced = N3.frac (247518587368750000000) (507035320471122566749) := by simp only [q11EdgeS005G014082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (507035320471122566749 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 507035320471122566749 ≤ (247518587368750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (507035320471122566749 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 507035320471122566749 ≤ (247518587368750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (507035320471122566749 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (247518587368750000000 : Int) * 8 < (5 : Int) * 507035320471122566749 := by decide +kernel
  have hBridge37 : q11EdgeS005G014082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G014082F01AtanIndex]
theorem q11EdgeS005G014082F01AtanRatio_exact : (q11EdgeS005G014082F01AtanReduced - (q11EdgeS005G014082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082F01AtanReduced * ((q11EdgeS005G014082F01AtanIndex : Rat) / 4)) = q11EdgeS005G014082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G014082F01AtanReduced = N3.frac (247518587368750000000) (507035320471122566749) := by simp only [q11EdgeS005G014082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G014082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G014082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G014082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (507035320471122566749 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1014070640942245133498 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((247518587368750000000 : Int) * 2 - (1 : Int) * 507035320471122566749) * (1014070640942245133498 : Int) = (-11998145733622566749 : Int) * 507035320471122566749 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082F01AtanReduced - ((q11EdgeS005G014082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-11998145733622566749) (1014070640942245133498) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (507035320471122566749 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (507035320471122566749 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (247518587368750000000 : Int) * (1 : Int) * (507035320471122566749 : Int) = (123759293684375000000 : Int) * 507035320471122566749 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F01AtanReduced * ((q11EdgeS005G014082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (123759293684375000000) (507035320471122566749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (507035320471122566749 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (507035320471122566749 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 507035320471122566749 + (123759293684375000000 : Int) * 1) * (507035320471122566749 : Int) = (630794614155497566749 : Int) * 1 * 507035320471122566749 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082F01AtanReduced * ((q11EdgeS005G014082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (630794614155497566749) (507035320471122566749) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1014070640942245133498 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (507035320471122566749 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1261589228310995133498 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (630794614155497566749 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-11998145733622566749 : Int) * 507035320471122566749 * (1261589228310995133498 : Int) = (-11998145733622566749 : Int) * 1014070640942245133498 * (630794614155497566749 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082F01AtanReduced - ((q11EdgeS005G014082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082F01AtanReduced * ((q11EdgeS005G014082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-11998145733622566749) (1261589228310995133498) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082F01AtanRatio = N3.frac (-11998145733622566749) (1261589228310995133498) := by simp only [q11EdgeS005G014082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1261589228310995133498 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1261589228310995133498 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-11998145733622566749 : Int) * 1261589228310995133498 = (-11998145733622566749 : Int) * 1261589228310995133498 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082F01AtanReduced - ((q11EdgeS005G014082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082F01AtanReduced * ((q11EdgeS005G014082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082F01AtanDown_exact : rdn q11EdgeS005G014082F01AtanRatio = q11EdgeS005G014082F01AtanDown := by
  have hBridge1 : q11EdgeS005G014082F01AtanRatio = N3.frac (-11998145733622566749) (1261589228310995133498) := by simp only [q11EdgeS005G014082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1261589228310995133498 : Nat) := by decide +kernel
  have hInt3 : (-10456732231 : Int) * 1261589228310995133498 ≤ (-11998145733622566749 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-11998145733622566749 : Int) * 1099511627776 < ((-10456732231 : Int)+1) * 1261589228310995133498 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082F01AtanRatio) = N3.frac (-10456732231) 1099511627776 := root129_rdn_cert (-10456732231 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-10456732231 : Int) * 1099511627776 = (-10456732231 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082F01AtanRatio) = q11EdgeS005G014082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082F01AtanUp_exact : rup q11EdgeS005G014082F01AtanRatio = q11EdgeS005G014082F01AtanUp := by
  have hBridge1 : q11EdgeS005G014082F01AtanRatio = N3.frac (-11998145733622566749) (1261589228310995133498) := by simp only [q11EdgeS005G014082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1261589228310995133498 : Nat) := by decide +kernel
  have hInt3 : ((-10456732230 : Int)-1) * 1261589228310995133498 < (-11998145733622566749 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-11998145733622566749 : Int) * 1099511627776 ≤ (-10456732230 : Int) * 1261589228310995133498 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082F01AtanRatio) = N3.frac (-10456732230) 1099511627776 := root129_rup_cert (-10456732230 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082F01AtanUp = N3.frac (-5228366115) (549755813888) := by simp only [q11EdgeS005G014082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-10456732230 : Int) * 549755813888 = (-5228366115 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082F01AtanRatio) = q11EdgeS005G014082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082F01AtanH0 : Rat := ((813384189573089346216581838877469663980489952148626048528033151465200709232354829306871752284924639906920349646889699235583 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G014082F01AtanH1 : Rat := ((224266468411650699957839309634760973420305778384556283922028658778358195401704994258718316687315537 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G014082F01AtanH2 : Rat := ((111304174346703821235725545423554981537449832262558872318686788043584359263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G014082F01AtanH3 : Rat := ((13152589489315089744217282027372005813821581795325 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G014082F01AtanH4 : Rat := ((1208836356956396673966517 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G014082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082F01AtanP1 : Rat := ((109343248950834237361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G014082F01AtanP2 : Rat := ((11955946091124112549395123993874488244321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G014082F01AtanP3 : Rat := ((1307301989884537320751647859955010813539557159951117874276881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G014082F01AtanP4 : Rat := ((142944646933865946180584758182965348431887995013103754792078075876961624988751041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G014082F01AtanP5 : Rat := ((15630032115878808104178165939044988800914801324664426101617261375268538848467100252363544273129842801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G014082F01AtanP6 : Rat := ((1709038492756070919309126716496061741935198087300121836680941563214799918372435725294066019971037394251130812218651088161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G014082F01AtanH6_exact : hsum (-q11EdgeS005G014082F01AtanDown ^ 2) 6 0 = q11EdgeS005G014082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge8 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (-109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082F01AtanH5_exact : hsum (-q11EdgeS005G014082F01AtanDown ^ 2) 5 1 = q11EdgeS005G014082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge8 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (-109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-109343248950834237361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH6)) = q11EdgeS005G014082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F01AtanDown ^ 2) 5 0 q11EdgeS005G014082F01AtanH6 q11EdgeS005G014082F01AtanH5 q11EdgeS005G014082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d11ffab577421d4a : q11EdgeS005G014082F01AtanH4 = N3.frac (1208836356956396673966517) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanH4_exact : hsum (-q11EdgeS005G014082F01AtanDown ^ 2) 4 2 = q11EdgeS005G014082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge8 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (-109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F01AtanH4 = N3.frac (1208836356956396673966517) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d11ffab577421d4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-109343248950834237361 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-9940295359166748851 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH5) = N3.frac (-9940295359166748851) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-9940295359166748851 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208836356956396673966517 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH5)) = N3.frac (1208836356956396673966517) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208836356956396673966517 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208836356956396673966517 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH5)) = q11EdgeS005G014082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F01AtanDown ^ 2) 4 1 q11EdgeS005G014082F01AtanH5 q11EdgeS005G014082F01AtanH4 q11EdgeS005G014082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c953c17f0a6aff48 : q11EdgeS005G014082F01AtanH3 = N3.frac (13152589489315089744217282027372005813821581795325) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanH3_exact : hsum (-q11EdgeS005G014082F01AtanDown ^ 2) 3 3 = q11EdgeS005G014082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge8 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (-109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F01AtanH3 = N3.frac (13152589489315089744217282027372005813821581795325) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c953c17f0a6aff48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F01AtanH4 = N3.frac (1208836356956396673966517) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d11ffab577421d4a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-109343248950834237361 : Int) * (1208836356956396673966517 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-132178094719502802268781010648766154544441637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH4) = N3.frac (-132178094719502802268781010648766154544441637) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-132178094719502802268781010648766154544441637 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13152589489315089744217282027372005813821581795325 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH4)) = N3.frac (13152589489315089744217282027372005813821581795325) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13152589489315089744217282027372005813821581795325 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13152589489315089744217282027372005813821581795325 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH4)) = q11EdgeS005G014082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F01AtanDown ^ 2) 3 2 q11EdgeS005G014082F01AtanH4 q11EdgeS005G014082F01AtanH3 q11EdgeS005G014082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8368cecb6ea6cdc4 : q11EdgeS005G014082F01AtanH2 = N3.frac (111304174346703821235725545423554981537449832262558872318686788043584359263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanH2_exact : hsum (-q11EdgeS005G014082F01AtanDown ^ 2) 2 4 = q11EdgeS005G014082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge8 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (-109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F01AtanH2 = N3.frac (111304174346703821235725545423554981537449832262558872318686788043584359263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8368cecb6ea6cdc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F01AtanH3 = N3.frac (13152589489315089744217282027372005813821581795325) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c953c17f0a6aff48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-109343248950834237361 : Int) * (13152589489315089744217282027372005813821581795325 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-1438146866878305604439424649776991936330648121024408594880527570137325 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH3) = N3.frac (-1438146866878305604439424649776991936330648121024408594880527570137325) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-1438146866878305604439424649776991936330648121024408594880527570137325 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111304174346703821235725545423554981537449832262558872318686788043584359263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH3)) = N3.frac (111304174346703821235725545423554981537449832262558872318686788043584359263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111304174346703821235725545423554981537449832262558872318686788043584359263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111304174346703821235725545423554981537449832262558872318686788043584359263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH3)) = q11EdgeS005G014082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F01AtanDown ^ 2) 2 3 q11EdgeS005G014082F01AtanH3 q11EdgeS005G014082F01AtanH2 q11EdgeS005G014082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_425586916b017e13 : q11EdgeS005G014082F01AtanH1 = N3.frac (224266468411650699957839309634760973420305778384556283922028658778358195401704994258718316687315537) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanH1_exact : hsum (-q11EdgeS005G014082F01AtanDown ^ 2) 1 5 = q11EdgeS005G014082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge8 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (-109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F01AtanH1 = N3.frac (224266468411650699957839309634760973420305778384556283922028658778358195401704994258718316687315537) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_425586916b017e13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F01AtanH2 = N3.frac (111304174346703821235725545423554981537449832262558872318686788043584359263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8368cecb6ea6cdc4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-109343248950834237361 : Int) * (111304174346703821235725545423554981537449832262558872318686788043584359263 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-12170360044858693637969513041998612978196462892256922410710042974875805262263493692702441024943 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH2) = N3.frac (-12170360044858693637969513041998612978196462892256922410710042974875805262263493692702441024943) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-12170360044858693637969513041998612978196462892256922410710042974875805262263493692702441024943 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224266468411650699957839309634760973420305778384556283922028658778358195401704994258718316687315537 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH2)) = N3.frac (224266468411650699957839309634760973420305778384556283922028658778358195401704994258718316687315537) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224266468411650699957839309634760973420305778384556283922028658778358195401704994258718316687315537 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224266468411650699957839309634760973420305778384556283922028658778358195401704994258718316687315537 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH2)) = q11EdgeS005G014082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F01AtanDown ^ 2) 1 4 q11EdgeS005G014082F01AtanH2 q11EdgeS005G014082F01AtanH1 q11EdgeS005G014082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e534ea6963e192e3 : q11EdgeS005G014082F01AtanH0 = N3.frac (813384189573089346216581838877469663980489952148626048528033151465200709232354829306871752284924639906920349646889699235583) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanH0_exact : hsum (-q11EdgeS005G014082F01AtanDown ^ 2) 0 6 = q11EdgeS005G014082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge8 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (-109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F01AtanH0 = N3.frac (813384189573089346216581838877469663980489952148626048528033151465200709232354829306871752284924639906920349646889699235583) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e534ea6963e192e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F01AtanH1 = N3.frac (224266468411650699957839309634760973420305778384556283922028658778358195401704994258718316687315537) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_425586916b017e13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-109343248950834237361 : Int) * (224266468411650699957839309634760973420305778384556283922028658778358195401704994258718316687315537 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-24522024286859525032700303479076433367372592579358013624545845103291702950147001466533998318776995389149524525761177857 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH1) = N3.frac (-24522024286859525032700303479076433367372592579358013624545845103291702950147001466533998318776995389149524525761177857) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-24522024286859525032700303479076433367372592579358013624545845103291702950147001466533998318776995389149524525761177857 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813384189573089346216581838877469663980489952148626048528033151465200709232354829306871752284924639906920349646889699235583 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH1)) = N3.frac (813384189573089346216581838877469663980489952148626048528033151465200709232354829306871752284924639906920349646889699235583) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813384189573089346216581838877469663980489952148626048528033151465200709232354829306871752284924639906920349646889699235583 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813384189573089346216581838877469663980489952148626048528033151465200709232354829306871752284924639906920349646889699235583 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082F01AtanDown ^ 2)) * q11EdgeS005G014082F01AtanH1)) = q11EdgeS005G014082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F01AtanDown ^ 2) 0 5 q11EdgeS005G014082F01AtanH1 q11EdgeS005G014082F01AtanH0 q11EdgeS005G014082F01AtanH1_exact hBridge33
theorem q11EdgeS005G014082F01AtanP0_exact : (q11EdgeS005G014082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G014082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df8d34ebeb85ec2a : q11EdgeS005G014082F01AtanP1 = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanP1_exact : (q11EdgeS005G014082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G014082F01AtanP1 = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df8d34ebeb85ec2a
  have hBridge2 : q11EdgeS005G014082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge10 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (109343248950834237361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F01AtanP0 * (q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109343248950834237361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (109343248950834237361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F01AtanP0 * (q11EdgeS005G014082F01AtanDown ^ 2)) = q11EdgeS005G014082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F01AtanDown ^ 2) 0 q11EdgeS005G014082F01AtanP0 q11EdgeS005G014082F01AtanP1 q11EdgeS005G014082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_792e8693fd78eb5c : q11EdgeS005G014082F01AtanP2 = N3.frac (11955946091124112549395123993874488244321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanP2_exact : (q11EdgeS005G014082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G014082F01AtanP2 = N3.frac (11955946091124112549395123993874488244321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_792e8693fd78eb5c
  have hBridge2 : q11EdgeS005G014082F01AtanP1 = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df8d34ebeb85ec2a
  have hBridge3 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge10 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109343248950834237361 : Int) * (109343248950834237361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11955946091124112549395123993874488244321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F01AtanP1 * (q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (11955946091124112549395123993874488244321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11955946091124112549395123993874488244321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11955946091124112549395123993874488244321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F01AtanP1 * (q11EdgeS005G014082F01AtanDown ^ 2)) = q11EdgeS005G014082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F01AtanDown ^ 2) 1 q11EdgeS005G014082F01AtanP1 q11EdgeS005G014082F01AtanP2 q11EdgeS005G014082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0a9028b102194f3f : q11EdgeS005G014082F01AtanP3 = N3.frac (1307301989884537320751647859955010813539557159951117874276881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanP3_exact : (q11EdgeS005G014082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G014082F01AtanP3 = N3.frac (1307301989884537320751647859955010813539557159951117874276881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a9028b102194f3f
  have hBridge2 : q11EdgeS005G014082F01AtanP2 = N3.frac (11955946091124112549395123993874488244321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_792e8693fd78eb5c
  have hBridge3 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge10 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11955946091124112549395123993874488244321 : Int) * (109343248950834237361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1307301989884537320751647859955010813539557159951117874276881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F01AtanP2 * (q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (1307301989884537320751647859955010813539557159951117874276881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1307301989884537320751647859955010813539557159951117874276881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1307301989884537320751647859955010813539557159951117874276881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F01AtanP2 * (q11EdgeS005G014082F01AtanDown ^ 2)) = q11EdgeS005G014082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F01AtanDown ^ 2) 2 q11EdgeS005G014082F01AtanP2 q11EdgeS005G014082F01AtanP3 q11EdgeS005G014082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6c0805b915c1e82e : q11EdgeS005G014082F01AtanP4 = N3.frac (142944646933865946180584758182965348431887995013103754792078075876961624988751041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanP4_exact : (q11EdgeS005G014082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G014082F01AtanP4 = N3.frac (142944646933865946180584758182965348431887995013103754792078075876961624988751041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c0805b915c1e82e
  have hBridge2 : q11EdgeS005G014082F01AtanP3 = N3.frac (1307301989884537320751647859955010813539557159951117874276881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a9028b102194f3f
  have hBridge3 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge10 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1307301989884537320751647859955010813539557159951117874276881 : Int) * (109343248950834237361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (142944646933865946180584758182965348431887995013103754792078075876961624988751041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F01AtanP3 * (q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (142944646933865946180584758182965348431887995013103754792078075876961624988751041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142944646933865946180584758182965348431887995013103754792078075876961624988751041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (142944646933865946180584758182965348431887995013103754792078075876961624988751041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F01AtanP3 * (q11EdgeS005G014082F01AtanDown ^ 2)) = q11EdgeS005G014082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F01AtanDown ^ 2) 3 q11EdgeS005G014082F01AtanP3 q11EdgeS005G014082F01AtanP4 q11EdgeS005G014082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac6acf959ef8bce9 : q11EdgeS005G014082F01AtanP5 = N3.frac (15630032115878808104178165939044988800914801324664426101617261375268538848467100252363544273129842801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanP5_exact : (q11EdgeS005G014082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G014082F01AtanP5 = N3.frac (15630032115878808104178165939044988800914801324664426101617261375268538848467100252363544273129842801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac6acf959ef8bce9
  have hBridge2 : q11EdgeS005G014082F01AtanP4 = N3.frac (142944646933865946180584758182965348431887995013103754792078075876961624988751041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c0805b915c1e82e
  have hBridge3 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge10 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142944646933865946180584758182965348431887995013103754792078075876961624988751041 : Int) * (109343248950834237361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15630032115878808104178165939044988800914801324664426101617261375268538848467100252363544273129842801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F01AtanP4 * (q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (15630032115878808104178165939044988800914801324664426101617261375268538848467100252363544273129842801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15630032115878808104178165939044988800914801324664426101617261375268538848467100252363544273129842801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15630032115878808104178165939044988800914801324664426101617261375268538848467100252363544273129842801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F01AtanP4 * (q11EdgeS005G014082F01AtanDown ^ 2)) = q11EdgeS005G014082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F01AtanDown ^ 2) 4 q11EdgeS005G014082F01AtanP4 q11EdgeS005G014082F01AtanP5 q11EdgeS005G014082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fb55ff7edc20c8e8 : q11EdgeS005G014082F01AtanP6 = N3.frac (1709038492756070919309126716496061741935198087300121836680941563214799918372435725294066019971037394251130812218651088161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanP6_exact : (q11EdgeS005G014082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G014082F01AtanP6 = N3.frac (1709038492756070919309126716496061741935198087300121836680941563214799918372435725294066019971037394251130812218651088161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fb55ff7edc20c8e8
  have hBridge2 : q11EdgeS005G014082F01AtanP5 = N3.frac (15630032115878808104178165939044988800914801324664426101617261375268538848467100252363544273129842801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac6acf959ef8bce9
  have hBridge3 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10456732231 : Int) * (-10456732231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109343248950834237361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F01AtanDown ^ 2) = (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanDown) := pow_two q11EdgeS005G014082F01AtanDown
  have hBridge10 : (q11EdgeS005G014082F01AtanDown ^ 2) = N3.frac (109343248950834237361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15630032115878808104178165939044988800914801324664426101617261375268538848467100252363544273129842801 : Int) * (109343248950834237361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1709038492756070919309126716496061741935198087300121836680941563214799918372435725294066019971037394251130812218651088161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F01AtanP5 * (q11EdgeS005G014082F01AtanDown ^ 2)) = N3.frac (1709038492756070919309126716496061741935198087300121836680941563214799918372435725294066019971037394251130812218651088161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1709038492756070919309126716496061741935198087300121836680941563214799918372435725294066019971037394251130812218651088161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1709038492756070919309126716496061741935198087300121836680941563214799918372435725294066019971037394251130812218651088161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F01AtanP5 * (q11EdgeS005G014082F01AtanDown ^ 2)) = q11EdgeS005G014082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F01AtanDown ^ 2) 5 q11EdgeS005G014082F01AtanP5 q11EdgeS005G014082F01AtanP6 q11EdgeS005G014082F01AtanP5_exact hBridge19
def q11EdgeS005G014082F01AtanSeries : QI := ⟨((-133670237247906200869725305271735258721179200539445074014047091050706373920011159058526506144981362245655299413548594900137550486594337112313544938640272148989 : Rat) / (4095 * 2 ^ 520)), ((-133670237235122640556181305825524146595274098714630843645866067268270329880681720483492150208283670677043142076906178051182453973443664087801064073009747047939 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G014082F01AtanShifted : QI := ⟨((608750251679999795997420014822157960546662201177687918931844480862791722359635613851062098917544503997783272140929685126462434231652752295622624966582259092890716560505460883 : Rat) / (390529632568359375 * 2 ^ 520)), ((121750050336243786262617236466921226346952422835004544368730884098268630838677164779713242911345211993696766317088539126623646642296216850141360933411589317991752727592693321 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS005G014082F01AtanPositive : QI := ⟨((299365821999401612464164011312449654688128173781939574865592430932142590146499228904079592501380012578788266882872426226289611820608003066351434920745046030071609449355415991 : Rat) / (78105926513671875 * 2 ^ 520)), ((1496829109998227197643188491344363795107592787811287186503935668878537557722713393644078912094220190015765389372912430399870298568619526532232726636978617989702784484474333037 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G014082F01AtanValue : QI := ⟨((153472413235 : Rat) / 137438953472), ((613889652941 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c1f6d2365c31b53c : q11EdgeS005G014082F01AtanSeries.lo = N3.frac (-133670237247906200869725305271735258721179200539445074014047091050706373920011159058526506144981362245655299413548594900137550486594337112313544938640272148989) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1a3a359e653e980 : q11EdgeS005G014082F01AtanSeries.hi = N3.frac (-133670237235122640556181305825524146595274098714630843645866067268270329880681720483492150208283670677043142076906178051182453973443664087801064073009747047939) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanSeries_exact : atser q11EdgeS005G014082F01AtanRatio = q11EdgeS005G014082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082F01AtanRatio q11EdgeS005G014082F01AtanDown q11EdgeS005G014082F01AtanUp q11EdgeS005G014082F01AtanH0 q11EdgeS005G014082F01AtanP6 q11EdgeS005G014082F01AtanSeries
    q11EdgeS005G014082F01AtanDown_exact q11EdgeS005G014082F01AtanUp_exact q11EdgeS005G014082F01AtanH0_exact q11EdgeS005G014082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F01AtanDown = N3.frac (-10456732231) (1099511627776) := by simp only [q11EdgeS005G014082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082F01AtanUp = N3.frac (-5228366115) (549755813888) := by simp only [q11EdgeS005G014082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082F01AtanH0 = N3.frac (813384189573089346216581838877469663980489952148626048528033151465200709232354829306871752284924639906920349646889699235583) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e534ea6963e192e3
  have hBridge7 : q11EdgeS005G014082F01AtanP6 = N3.frac (1709038492756070919309126716496061741935198087300121836680941563214799918372435725294066019971037394251130812218651088161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fb55ff7edc20c8e8
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-10456732231 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-10456732231 : Int) * (813384189573089346216581838877469663980489952148626048528033151465200709232354829306871752284924639906920349646889699235583 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-8505340671294737496825649221239285895069529037804185704009254361962669131114024011641669241901219377520762860102420986898616818175673 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanH0) = N3.frac (-8505340671294737496825649221239285895069529037804185704009254361962669131114024011641669241901219377520762860102420986898616818175673) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G014082F01AtanDown) = N3.frac (10456732231) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-10456732231) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (10456732231 : Int) * (1709038492756070919309126716496061741935198087300121836680941563214799918372435725294066019971037394251130812218651088161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17870957891222066802861545588847568201459790152840735779848519707495722282661217710658322104073036406972053672323977452916351217191 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G014082F01AtanDown) * q11EdgeS005G014082F01AtanP6) = N3.frac (17870957891222066802861545588847568201459790152840735779848519707495722282661217710658322104073036406972053672323977452916351217191) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17870957891222066802861545588847568201459790152840735779848519707495722282661217710658322104073036406972053672323977452916351217191 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17870957891222066802861545588847568201459790152840735779848519707495722282661217710658322104073036406972053672323977452916351217191 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G014082F01AtanDown) * q11EdgeS005G014082F01AtanP6) / (13 : Rat)) = N3.frac (17870957891222066802861545588847568201459790152840735779848519707495722282661217710658322104073036406972053672323977452916351217191) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-8505340671294737496825649221239285895069529037804185704009254361962669131114024011641669241901219377520762860102420986898616818175673 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17870957891222066802861545588847568201459790152840735779848519707495722282661217710658322104073036406972053672323977452916351217191 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-133670237247906200869725305271735258721179200539445074014047091050706373920011159058526506144981362245655299413548594900137550486594337112313544938640272148989 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanH0) - (((-q11EdgeS005G014082F01AtanDown) * q11EdgeS005G014082F01AtanP6) / (13 : Rat))) = N3.frac (-133670237247906200869725305271735258721179200539445074014047091050706373920011159058526506144981362245655299413548594900137550486594337112313544938640272148989) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-8505340671294737496825649221239285895069529037804185704009254361962669131114024011641669241901219377520762860102420986898616818175673 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17870957891222066802861545588847568201459790152840735779848519707495722282661217710658322104073036406972053672323977452916351217191 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-133670237247906200869725294013031787251277114736671353040079124131038577630347617753959090422676324169088141698805669334124614094200523548207749601339005318659 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanH0) + (((-q11EdgeS005G014082F01AtanDown) * q11EdgeS005G014082F01AtanP6) / (13 : Rat))) = N3.frac (-133670237247906200869725294013031787251277114736671353040079124131038577630347617753959090422676324169088141698805669334124614094200523548207749601339005318659) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-5228366115 : Int) * 1099511627776 - (-10456732231 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G014082F01AtanUp - q11EdgeS005G014082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-133670237247906200869725294013031787251277114736671353040079124131038577630347617753959090422676324169088141698805669334124614094200523548207749601339005318659 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-133670237235122640556181305825524146595274098714630843645866067268270329880681720483492150208283670677043142076906178051182453973443664087801064073009747047939 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanH0) + (((-q11EdgeS005G014082F01AtanDown) * q11EdgeS005G014082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G014082F01AtanUp - q11EdgeS005G014082F01AtanDown)) = N3.frac (-133670237235122640556181305825524146595274098714630843645866067268270329880681720483492150208283670677043142076906178051182453973443664087801064073009747047939) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G014082F01AtanSeries.lo = N3.frac (-133670237247906200869725305271735258721179200539445074014047091050706373920011159058526506144981362245655299413548594900137550486594337112313544938640272148989) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1f6d2365c31b53c
  have hBridge53 : q11EdgeS005G014082F01AtanSeries.hi = N3.frac (-133670237235122640556181305825524146595274098714630843645866067268270329880681720483492150208283670677043142076906178051182453973443664087801064073009747047939) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1a3a359e653e980
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-133670237247906200869725305271735258721179200539445074014047091050706373920011159058526506144981362245655299413548594900137550486594337112313544938640272148989 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-133670237247906200869725305271735258721179200539445074014047091050706373920011159058526506144981362245655299413548594900137550486594337112313544938640272148989 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanH0) - (((-q11EdgeS005G014082F01AtanDown) * q11EdgeS005G014082F01AtanP6) / (13 : Rat))) = q11EdgeS005G014082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-133670237235122640556181305825524146595274098714630843645866067268270329880681720483492150208283670677043142076906178051182453973443664087801064073009747047939 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-133670237235122640556181305825524146595274098714630843645866067268270329880681720483492150208283670677043142076906178051182453973443664087801064073009747047939 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G014082F01AtanDown * q11EdgeS005G014082F01AtanH0) + (((-q11EdgeS005G014082F01AtanDown) * q11EdgeS005G014082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G014082F01AtanUp - q11EdgeS005G014082F01AtanDown)) = q11EdgeS005G014082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_064df389f4f0cde6 : q11EdgeS005G014082F01AtanShifted.lo = N3.frac (608750251679999795997420014822157960546662201177687918931844480862791722359635613851062098917544503997783272140929685126462434231652752295622624966582259092890716560505460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_811020793d8a96f6 : q11EdgeS005G014082F01AtanShifted.hi = N3.frac (121750050336243786262617236466921226346952422835004544368730884098268630838677164779713242911345211993696766317088539126623646642296216850141360933411589317991752727592693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanShifted_exact : atanS q11EdgeS005G014082F01AtanReduced = q11EdgeS005G014082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082F01AtanReduced q11EdgeS005G014082F01AtanRatio q11EdgeS005G014082F01AtanIndex q11EdgeS005G014082F01AtanSeries q11EdgeS005G014082F01AtanShifted
    q11EdgeS005G014082F01AtanIndex_exact q11EdgeS005G014082F01AtanRatio_exact q11EdgeS005G014082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082F01AtanSeries.lo = N3.frac (-133670237247906200869725305271735258721179200539445074014047091050706373920011159058526506144981362245655299413548594900137550486594337112313544938640272148989) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1f6d2365c31b53c
  have hBridge9 : q11EdgeS005G014082F01AtanSeries.hi = N3.frac (-133670237235122640556181305825524146595274098714630843645866067268270329880681720483492150208283670677043142076906178051182453973443664087801064073009747047939) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1a3a359e653e980
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-133670237247906200869725305271735258721179200539445074014047091050706373920011159058526506144981362245655299413548594900137550486594337112313544938640272148989 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (608750251679999795997420014822157960546662201177687918931844480862791722359635613851062098917544503997783272140929685126462434231652752295622624966582259092890716560505460883 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G014082F01AtanSeries.lo) = N3.frac (608750251679999795997420014822157960546662201177687918931844480862791722359635613851062098917544503997783272140929685126462434231652752295622624966582259092890716560505460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-133670237235122640556181305825524146595274098714630843645866067268270329880681720483492150208283670677043142076906178051182453973443664087801064073009747047939 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (121750050336243786262617236466921226346952422835004544368730884098268630838677164779713242911345211993696766317088539126623646642296216850141360933411589317991752727592693321 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G014082F01AtanSeries.hi) = N3.frac (121750050336243786262617236466921226346952422835004544368730884098268630838677164779713242911345211993696766317088539126623646642296216850141360933411589317991752727592693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082F01AtanShifted.lo = N3.frac (608750251679999795997420014822157960546662201177687918931844480862791722359635613851062098917544503997783272140929685126462434231652752295622624966582259092890716560505460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_064df389f4f0cde6
  have hBridge21 : q11EdgeS005G014082F01AtanShifted.hi = N3.frac (121750050336243786262617236466921226346952422835004544368730884098268630838677164779713242911345211993696766317088539126623646642296216850141360933411589317991752727592693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_811020793d8a96f6
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (608750251679999795997420014822157960546662201177687918931844480862791722359635613851062098917544503997783272140929685126462434231652752295622624966582259092890716560505460883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (608750251679999795997420014822157960546662201177687918931844480862791722359635613851062098917544503997783272140929685126462434231652752295622624966582259092890716560505460883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G014082F01AtanSeries.lo) = q11EdgeS005G014082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (121750050336243786262617236466921226346952422835004544368730884098268630838677164779713242911345211993696766317088539126623646642296216850141360933411589317991752727592693321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (121750050336243786262617236466921226346952422835004544368730884098268630838677164779713242911345211993696766317088539126623646642296216850141360933411589317991752727592693321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G014082F01AtanSeries.hi) = q11EdgeS005G014082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_18642f6612e38caf : q11EdgeS005G014082F01AtanPositive.lo = N3.frac (299365821999401612464164011312449654688128173781939574865592430932142590146499228904079592501380012578788266882872426226289611820608003066351434920745046030071609449355415991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9af81c182c223190 : q11EdgeS005G014082F01AtanPositive.hi = N3.frac (1496829109998227197643188491344363795107592787811287186503935668878537557722713393644078912094220190015765389372912430399870298568619526532232726636978617989702784484474333037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F01AtanPositive_exact : atanP q11EdgeS005G014082F01AtanMagnitude = q11EdgeS005G014082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082F01AtanMagnitude q11EdgeS005G014082F01AtanReduced q11EdgeS005G014082F01AtanShifted q11EdgeS005G014082F01AtanPositive
    q11EdgeS005G014082F01AtanReduced_exact q11EdgeS005G014082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F01AtanMagnitude = N3.frac (507035320471122566749) (247518587368750000000) := by simp only [q11EdgeS005G014082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 247518587368750000000 < (507035320471122566749 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G014082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G014082F01AtanShifted.lo = N3.frac (608750251679999795997420014822157960546662201177687918931844480862791722359635613851062098917544503997783272140929685126462434231652752295622624966582259092890716560505460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_064df389f4f0cde6
  have hBridge24 : q11EdgeS005G014082F01AtanShifted.hi = N3.frac (121750050336243786262617236466921226346952422835004544368730884098268630838677164779713242911345211993696766317088539126623646642296216850141360933411589317991752727592693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_811020793d8a96f6
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) - (121750050336243786262617236466921226346952422835004544368730884098268630838677164779713242911345211993696766317088539126623646642296216850141360933411589317991752727592693321 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (299365821999401612464164011312449654688128173781939574865592430932142590146499228904079592501380012578788266882872426226289611820608003066351434920745046030071609449355415991 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082F01AtanShifted.hi) = N3.frac (299365821999401612464164011312449654688128173781939574865592430932142590146499228904079592501380012578788266882872426226289611820608003066351434920745046030071609449355415991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (608750251679999795997420014822157960546662201177687918931844480862791722359635613851062098917544503997783272140929685126462434231652752295622624966582259092890716560505460883 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1496829109998227197643188491344363795107592787811287186503935668878537557722713393644078912094220190015765389372912430399870298568619526532232726636978617989702784484474333037 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082F01AtanShifted.lo) = N3.frac (1496829109998227197643188491344363795107592787811287186503935668878537557722713393644078912094220190015765389372912430399870298568619526532232726636978617989702784484474333037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G014082F01AtanPositive.lo = N3.frac (299365821999401612464164011312449654688128173781939574865592430932142590146499228904079592501380012578788266882872426226289611820608003066351434920745046030071609449355415991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18642f6612e38caf
  have hBridge46 : q11EdgeS005G014082F01AtanPositive.hi = N3.frac (1496829109998227197643188491344363795107592787811287186503935668878537557722713393644078912094220190015765389372912430399870298568619526532232726636978617989702784484474333037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9af81c182c223190
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (299365821999401612464164011312449654688128173781939574865592430932142590146499228904079592501380012578788266882872426226289611820608003066351434920745046030071609449355415991 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (299365821999401612464164011312449654688128173781939574865592430932142590146499228904079592501380012578788266882872426226289611820608003066351434920745046030071609449355415991 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082F01AtanShifted.hi) = q11EdgeS005G014082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1496829109998227197643188491344363795107592787811287186503935668878537557722713393644078912094220190015765389372912430399870298568619526532232726636978617989702784484474333037 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1496829109998227197643188491344363795107592787811287186503935668878537557722713393644078912094220190015765389372912430399870298568619526532232726636978617989702784484474333037 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082F01AtanShifted.lo) = q11EdgeS005G014082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G014082F01AtanValue_exact : atanI q11EdgeS005G014082F01AtanArgument = q11EdgeS005G014082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082F01AtanArgument q11EdgeS005G014082F01AtanMagnitude q11EdgeS005G014082F01AtanPositive q11EdgeS005G014082F01AtanValue
    q11EdgeS005G014082F01AtanMagnitude_exact q11EdgeS005G014082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F01AtanArgument = N3.frac (507035320471122566749) (247518587368750000000) := by simp only [q11EdgeS005G014082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 247518587368750000000 ≤ (507035320471122566749 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G014082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082F01AtanPositive.lo = N3.frac (299365821999401612464164011312449654688128173781939574865592430932142590146499228904079592501380012578788266882872426226289611820608003066351434920745046030071609449355415991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18642f6612e38caf
  have hBridge10 : q11EdgeS005G014082F01AtanPositive.hi = N3.frac (1496829109998227197643188491344363795107592787811287186503935668878537557722713393644078912094220190015765389372912430399870298568619526532232726636978617989702784484474333037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9af81c182c223190
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1227779305880 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (299365821999401612464164011312449654688128173781939574865592430932142590146499228904079592501380012578788266882872426226289611820608003066351434920745046030071609449355415991 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 85443841488045410338673031601591257609584538510484946895767132050393240997465142895253462505843479080459522690911550538224410172342989286951175435182879504916470226030166016 rfl
  have hInt13 : (299365821999401612464164011312449654688128173781939574865592430932142590146499228904079592501380012578788266882872426226289611820608003066351434920745046030071609449355415991 : Int) * 1099511627776 < ((1227779305880 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 182646849298648608815407204568589112956958445060442059362914430996680116928077703149686358055648071390198096739135619277430483138765024404116430974387014895083529773969833983 rfl
  have hBridge14 : (rdn q11EdgeS005G014082F01AtanPositive.lo) = N3.frac (1227779305880) 1099511627776 := root129_rdn_cert (1227779305880 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1227779305882 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1496829109998227197643188491344363795107592787811287186503935668878537557722713393644078912094220190015765389372912430399870298568619526532232726636978617989702784484474333037 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 427219216283293186808097098062755731028414358746644878288840910497835107210961913887316631045772164797533274099200373691444267495472959354036789432640542964090917203803635711 rfl
  have hInt17 : (1496829109998227197643188491344363795107592787811287186503935668878537557722713393644078912094220190015765389372912430399870298568619526532232726636978617989702784484474333037 : Int) * 1099511627776 ≤ (1227779305882 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 913234237650176908962304082788146121804300559107990153004566904737531682416752316337382471761685587555754823051035475386830199060067109101301242615208929035909082796196364288 rfl
  have hBridge18 : (rup q11EdgeS005G014082F01AtanPositive.hi) = N3.frac (1227779305882) 1099511627776 := root129_rup_cert (1227779305882 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G014082F01AtanValue.lo = N3.frac (153472413235) (137438953472) := by simp only [q11EdgeS005G014082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G014082F01AtanValue.hi = N3.frac (613889652941) (549755813888) := by simp only [q11EdgeS005G014082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1227779305880 : Int) * 137438953472 = (153472413235 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G014082F01AtanPositive.lo) = q11EdgeS005G014082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1227779305882 : Int) * 549755813888 = (613889652941 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G014082F01AtanPositive.hi) = q11EdgeS005G014082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G014082F01 : EV := ⟨⟨((1108547126249 : Rat) / 1099511627776), ((1082565553 : Rat) / 1073741824)⟩, ⟨((498948838437 : Rat) / 549755813888), ((997897676883 : Rat) / 1099511627776)⟩, ⟨((153472413235 : Rat) / 137438953472), ((613889652941 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G014082F01AtU_exact : edge q11EdgeS005G014082F01U q11EdgeS005G014082Y = q11EdgeS005G014082F01 := by
  refine q11Edge082_exact q11EdgeS005G014082F01U q11EdgeS005G014082Y q11EdgeS005G014082F01LogArgument q11EdgeS005G014082F01AtanArgument q11EdgeS005G014082F01LogValue q11EdgeS005G014082F01AtanValue q11EdgeS005G014082F01
    q11EdgeS005G014082F01LogArgument_exact q11EdgeS005G014082F01AtanArgument_exact q11EdgeS005G014082F01LogValue_exact q11EdgeS005G014082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F01U = N3.frac (507035320471122566749) (227664057987200005000) := by simp only [q11EdgeS005G014082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (227664057987200005000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 227664057987200005000 ≤ (507035320471122566749 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G014082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082F01LogValue.lo = N3.frac (498948838437) (274877906944) := by simp only [q11EdgeS005G014082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082F01LogValue.hi = N3.frac (997897676883) (549755813888) := by simp only [q11EdgeS005G014082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (498948838437 : Int) * (549755813888 : Int) = (498948838437 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.lo) = N3.frac (498948838437) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (997897676883 : Int) * (1099511627776 : Int) = (997897676883 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.hi) = N3.frac (997897676883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082F01AtanValue.lo = N3.frac (153472413235) (137438953472) := by simp only [q11EdgeS005G014082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082F01AtanValue.hi = N3.frac (613889652941) (549755813888) := by simp only [q11EdgeS005G014082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((498948838437 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50806975451 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.lo) - (1 : Rat)) = N3.frac (-50806975451) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (507035320471122566749 : Int) * (-50806975451 : Int) * (125159639491797965835012669440000 : Int) = (-25760931079966242003228551878799 : Int) * 227664057987200005000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.lo) - (1 : Rat))) = N3.frac (-25760931079966242003228551878799) (125159639491797965835012669440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (391123873411868643234414592 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (153472413235 : Int) * (391123873411868643234414592 : Int) = (474840936550003141567578125 : Int) * 45532811597440001 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082F01AtanValue.lo) = N3.frac (474840936550003141567578125) (391123873411868643234414592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (391123873411868643234414592 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-25760931079966242003228551878799 : Int) * 391123873411868643234414592 + (474840936550003141567578125 : Int) * 125159639491797965835012669440000) * (125159639491797965835012669440000 : Int) = (126188168616034763298396448121201 : Int) * 125159639491797965835012669440000 * 391123873411868643234414592 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F01AtanValue.lo)) = N3.frac (126188168616034763298396448121201) (125159639491797965835012669440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((997897676883 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-101613950893 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.hi) - (1 : Rat)) = N3.frac (-101613950893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (14724663469623290098236784640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (507035320471122566749 : Int) * (-101613950893 : Int) * (14724663469623290098236784640000 : Int) = (-3030697773845245066012764744521 : Int) * 227664057987200005000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.hi) - (1 : Rat))) = N3.frac (-3030697773845245066012764744521) (14724663469623290098236784640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (613889652941 : Int) * (1564495493647474572937658368 : Int) = (1899363746203106548612421875 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082F01AtanValue.hi) = N3.frac (1899363746203106548612421875) (1564495493647474572937658368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14724663469623290098236784640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3030697773845245066012764744521 : Int) * 1564495493647474572937658368 + (1899363746203106548612421875 : Int) * 14724663469623290098236784640000) * (250319278983595931670025338880000 : Int) = (252376337237127881655770499343143 : Int) * 14724663469623290098236784640000 * 1564495493647474572937658368 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F01AtanValue.hi)) = N3.frac (252376337237127881655770499343143) (250319278983595931670025338880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (125159639491797965835012669440000 : Nat) := by decide +kernel
  have hInt79 : (1108547126249 : Int) * 125159639491797965835012669440000 ≤ (126188168616034763298396448121201 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (126188168616034763298396448121201 : Int) * 1099511627776 < ((1108547126249 : Int)+1) * 125159639491797965835012669440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F01AtanValue.lo))) = N3.frac (1108547126249) 1099511627776 := root129_rdn_cert (1108547126249 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (250319278983595931670025338880000 : Nat) := by decide +kernel
  have hInt83 : ((1108547126272 : Int)-1) * 250319278983595931670025338880000 < (252376337237127881655770499343143 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (252376337237127881655770499343143 : Int) * 1099511627776 ≤ (1108547126272 : Int) * 250319278983595931670025338880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F01AtanValue.hi))) = N3.frac (1108547126272) 1099511627776 := root129_rup_cert (1108547126272 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082F01.g.lo = N3.frac (1108547126249) (1099511627776) := by simp only [q11EdgeS005G014082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1108547126249 : Int) * 1099511627776 = (1108547126249 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F01AtanValue.lo))) = q11EdgeS005G014082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082F01.g.hi = N3.frac (1082565553) (1073741824) := by simp only [q11EdgeS005G014082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1073741824 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1108547126272 : Int) * 1073741824 = (1082565553 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F01AtanValue.hi))) = q11EdgeS005G014082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082F01.l.lo = N3.frac (498948838437) (549755813888) := by simp only [q11EdgeS005G014082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (498948838437 : Int) * 549755813888 = (498948838437 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.lo) = q11EdgeS005G014082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082F01.l.hi = N3.frac (997897676883) (1099511627776) := by simp only [q11EdgeS005G014082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (997897676883 : Int) * 1099511627776 = (997897676883 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F01LogValue.hi) = q11EdgeS005G014082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082F01.a.lo = N3.frac (153472413235) (137438953472) := by simp only [q11EdgeS005G014082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (153472413235 : Int) * 137438953472 = (153472413235 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082F01AtanValue.lo = q11EdgeS005G014082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082F01.a.hi = N3.frac (613889652941) (549755813888) := by simp only [q11EdgeS005G014082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (613889652941 : Int) * 549755813888 = (613889652941 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082F01AtanValue.hi = q11EdgeS005G014082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082F01_exact : edge (q11EdgeS005G014082X + frequencyEdge 1) q11EdgeS005G014082Y = q11EdgeS005G014082F01 := by
  rw [q11EdgeS005G014082F01U_exact]
  exact q11EdgeS005G014082F01AtU_exact

end Li2Lean.P0.Q11Data
end
