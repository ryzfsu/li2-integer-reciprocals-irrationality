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

def q11EdgeS005G014082F03U : Rat := ((962363436445522576749 : Rat) / 227664057987200005000)
def q11EdgeS005G014082F03LogArgument : Rat := ((987408834900256898798449628021068595409001 : Rat) / 51830923299199166392004419872000025000000)
def q11EdgeS005G014082F03AtanArgument : Rat := ((962363436445522576749 : Rat) / 247518587368750000000)
theorem q11EdgeS005G014082F03U_exact : q11EdgeS005G014082X + frequencyEdge 3 = q11EdgeS005G014082F03U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 2 + (7 : Int) * 227664057987200005000) * (227664057987200005000 : Int) = (962363436445522576749 : Int) * 227664057987200005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X + frequencyEdge 3) = N3.frac (962363436445522576749) (227664057987200005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082F03U = N3.frac (962363436445522576749) (227664057987200005000) := by simp only [q11EdgeS005G014082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (962363436445522576749 : Int) * 227664057987200005000 = (962363436445522576749 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X + frequencyEdge 3) = q11EdgeS005G014082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082F03LogArgument_exact : q11EdgeS005G014082F03U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082F03LogArgument := by
  have hBridge1 : q11EdgeS005G014082F03U = N3.frac (962363436445522576749) (227664057987200005000) := by simp only [q11EdgeS005G014082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (962363436445522576749 : Int) * (962363436445522576749 : Int) * (51830923299199166392004419872000025000000 : Int) = (926143383807235371749973065521068595409001 : Int) * 227664057987200005000 * 227664057987200005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F03U * q11EdgeS005G014082F03U) = N3.frac (926143383807235371749973065521068595409001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03U ^ 2) = (q11EdgeS005G014082F03U * q11EdgeS005G014082F03U) := pow_two q11EdgeS005G014082F03U
  have hBridge8 : (q11EdgeS005G014082F03U ^ 2) = N3.frac (926143383807235371749973065521068595409001) (51830923299199166392004419872000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((926143383807235371749973065521068595409001 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 51830923299199166392004419872000025000000) * (51830923299199166392004419872000025000000 : Int) = (987408834900256898798449628021068595409001 : Int) * 51830923299199166392004419872000025000000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082F03U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (987408834900256898798449628021068595409001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082F03LogArgument = N3.frac (987408834900256898798449628021068595409001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (987408834900256898798449628021068595409001 : Int) * 51830923299199166392004419872000025000000 = (987408834900256898798449628021068595409001 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082F03U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082F03AtanArgument_exact : q11EdgeS005G014082F03U / q11EdgeS005G014082Y = q11EdgeS005G014082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G014082F03U = N3.frac (962363436445522576749) (227664057987200005000) := by simp only [q11EdgeS005G014082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (962363436445522576749 : Int) * 45532811597440001 * (247518587368750000000 : Int) = (962363436445522576749 : Int) * 227664057987200005000 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F03U / q11EdgeS005G014082Y) = N3.frac (962363436445522576749) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082F03AtanArgument = N3.frac (962363436445522576749) (247518587368750000000) := by simp only [q11EdgeS005G014082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (962363436445522576749 : Int) * 247518587368750000000 = (962363436445522576749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082F03U / q11EdgeS005G014082Y) = q11EdgeS005G014082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082F03LogK : Int := 4
def q11EdgeS005G014082F03LogDown : Rat := ((40910795947 : Rat) / 34359738368)
def q11EdgeS005G014082F03LogUp : Rat := ((1309145470305 : Rat) / 1099511627776)
def q11EdgeS005G014082F03LogY : Rat := ((6551057579 : Rat) / 75270534315)
theorem q11EdgeS005G014082F03LogK_exact : logRed q11EdgeS005G014082F03LogArgument = q11EdgeS005G014082F03LogK := by
  have hBridge1 : q11EdgeS005G014082F03LogArgument = N3.frac (987408834900256898798449628021068595409001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830923299199166392004419872000025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-5349563568257398602593905596035489408999 : Int) * 987408834900256898798449628021068595409001 + (101912256119109374108176222117285231859607 : Int) * 51830923299199166392004419872000025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082F03LogArgument.num = (987408834900256898798449628021068595409001 : Int) ∧ q11EdgeS005G014082F03LogArgument.den = (51830923299199166392004419872000025000000 : Nat) := N3.canonical hInt2 (-5349563568257398602593905596035489408999) (101912256119109374108176222117285231859607) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 987408834900256898798449628021068595409001 := by decide +kernel
  have hInt6 : (987408834900256898798449628021068595409001 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 987408834900256898798449628021068595409001 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 51830923299199166392004419872000025000000 := by decide +kernel
  have hInt9 : (51830923299199166392004419872000025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 51830923299199166392004419872000025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (829294772787186662272070717952000400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (987408834900256898798449628021068595409001 : Int) * 1 * (829294772787186662272070717952000400000000 : Int) = (987408834900256898798449628021068595409001 : Int) * 51830923299199166392004419872000025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F03LogArgument / pow2z (4 : Int)) = N3.frac (987408834900256898798449628021068595409001) (829294772787186662272070717952000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (829294772787186662272070717952000400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (987408834900256898798449628021068595409001 : Int) * 3 ≤ (4 : Int) * 829294772787186662272070717952000400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G014082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (829294772787186662272070717952000400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 829294772787186662272070717952000400000000 ≤ (987408834900256898798449628021068595409001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G014082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 135 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 987408834900256898798449628021068595409001 : Int) - (Nat.log2 51830923299199166392004419872000025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G014082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G014082F03LogDown_exact : rdn (q11EdgeS005G014082F03LogArgument / pow2z q11EdgeS005G014082F03LogK) = q11EdgeS005G014082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G014082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G014082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F03LogArgument = N3.frac (987408834900256898798449628021068595409001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (829294772787186662272070717952000400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (987408834900256898798449628021068595409001 : Int) * 1 * (829294772787186662272070717952000400000000 : Int) = (987408834900256898798449628021068595409001 : Int) * 51830923299199166392004419872000025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F03LogArgument / pow2z q11EdgeS005G014082F03LogK) = N3.frac (987408834900256898798449628021068595409001) (829294772787186662272070717952000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (829294772787186662272070717952000400000000 : Nat) := by decide +kernel
  have hInt17 : (1309145470304 : Int) * 829294772787186662272070717952000400000000 ≤ (987408834900256898798449628021068595409001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (987408834900256898798449628021068595409001 : Int) * 1099511627776 < ((1309145470304 : Int)+1) * 829294772787186662272070717952000400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082F03LogArgument / pow2z q11EdgeS005G014082F03LogK)) = N3.frac (1309145470304) 1099511627776 := root129_rdn_cert (1309145470304 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082F03LogDown = N3.frac (40910795947) (34359738368) := by simp only [q11EdgeS005G014082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1309145470304 : Int) * 34359738368 = (40910795947 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082F03LogArgument / pow2z q11EdgeS005G014082F03LogK)) = q11EdgeS005G014082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082F03LogUp_exact : rup (q11EdgeS005G014082F03LogArgument / pow2z q11EdgeS005G014082F03LogK) = q11EdgeS005G014082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G014082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G014082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F03LogArgument = N3.frac (987408834900256898798449628021068595409001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (829294772787186662272070717952000400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (987408834900256898798449628021068595409001 : Int) * 1 * (829294772787186662272070717952000400000000 : Int) = (987408834900256898798449628021068595409001 : Int) * 51830923299199166392004419872000025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F03LogArgument / pow2z q11EdgeS005G014082F03LogK) = N3.frac (987408834900256898798449628021068595409001) (829294772787186662272070717952000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (829294772787186662272070717952000400000000 : Nat) := by decide +kernel
  have hInt17 : ((1309145470305 : Int)-1) * 829294772787186662272070717952000400000000 < (987408834900256898798449628021068595409001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (987408834900256898798449628021068595409001 : Int) * 1099511627776 ≤ (1309145470305 : Int) * 829294772787186662272070717952000400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082F03LogArgument / pow2z q11EdgeS005G014082F03LogK)) = N3.frac (1309145470305) 1099511627776 := root129_rup_cert (1309145470305 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082F03LogUp = N3.frac (1309145470305) (1099511627776) := by simp only [q11EdgeS005G014082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1309145470305 : Int) * 1099511627776 = (1309145470305 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082F03LogArgument / pow2z q11EdgeS005G014082F03LogK)) = q11EdgeS005G014082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082F03LogY_exact : logCoordinate q11EdgeS005G014082F03LogDown = q11EdgeS005G014082F03LogY := by
  have hBridge1 : q11EdgeS005G014082F03LogDown = N3.frac (40910795947) (34359738368) := by simp only [q11EdgeS005G014082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((40910795947 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (6551057579 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082F03LogDown - (1 : Rat)) = N3.frac (6551057579) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((40910795947 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (75270534315 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082F03LogDown + (1 : Rat)) = N3.frac (75270534315) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6551057579 : Int) * 34359738368 * (75270534315 : Int) = (6551057579 : Int) * 34359738368 * (75270534315 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082F03LogDown - (1 : Rat)) / (q11EdgeS005G014082F03LogDown + (1 : Rat))) = N3.frac (6551057579) (75270534315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082F03LogDown = ((q11EdgeS005G014082F03LogDown - (1 : Rat)) / (q11EdgeS005G014082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082F03LogDown = N3.frac (6551057579) (75270534315) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6551057579 : Int) * 75270534315 = (6551057579 : Int) * 75270534315 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082F03LogDown = q11EdgeS005G014082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082F03LogH0 : Rat := ((13656108528786227352768541263290323308069412451213790336871932395527711150154893709573362029904246385053673404 : Rat) / 13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125)
def q11EdgeS005G014082F03LogH1 : Rat := ((805073567807973750036994243658738726650247445949731125107990287604149374319044667848719 : Rat) / 2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125)
def q11EdgeS005G014082F03LogH2 : Rat := ((85332424522864208060117221802269955828347915428053618864391561184 : Rat) / 424352513441765330454242527116276297893853443242307729963522203125)
def q11EdgeS005G014082F03LogH3 : Rat := ((10763305275331783362339450060580841784309799 : Rat) / 74899131357099414975707610678149324654068125)
def q11EdgeS005G014082F03LogH4 : Rat := ((211139508065157837652 : Rat) / 1888551112021864173075)
def q11EdgeS005G014082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082F03LogP1 : Rat := ((42916355403373341241 : Rat) / 5665653336065592519225)
def q11EdgeS005G014082F03LogP2 : Rat := ((1841813561108652183179845533928231420081 : Rat) / 32099627724471177846731833147778281994600625)
def q11EdgeS005G014082F03LogP3 : Rat := ((79043925375291600752253043142611997177252660570951232860521 : Rat) / 181865362903613713051818225906975556240222904246703312841509515625)
def q11EdgeS005G014082F03LogP4 : Rat := ((3392277193883734849837596509458351169263497271197912012491242265571589890046561 : Rat) / 1030386100049638687119997556770782706286883202063235080967837247666953277281653250390625)
def q11EdgeS005G014082F03LogP5 : Rat := ((145584173679472379654027679809780166735791307708796902606826270521597550550060053037812119631522201 : Rat) / 5837810445181850813352753088869456626829828580392349834234319517663409348661197468908161430941030809072265625)
def q11EdgeS005G014082F03LogP6 : Rat := ((6247942138734667426825851841561270915562352133455188747757148501818091321648570325988694376472822776668874964240391441 : Rat) / 33075010224063114881183835240833463749994073368118700209171559045484546267493030478255385411828464741117463876544764887422119140625)
theorem q11EdgeS005G014082F03LogH6_exact : hsum (q11EdgeS005G014082F03LogY ^ 2) 6 0 = q11EdgeS005G014082F03LogH6 := by
  have hBridge1 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge8 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082F03LogH5_exact : hsum (q11EdgeS005G014082F03LogY ^ 2) 5 1 = q11EdgeS005G014082F03LogH5 := by
  have hBridge1 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge8 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42916355403373341241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5665653336065592519225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH6)) = q11EdgeS005G014082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F03LogY ^ 2) 5 0 q11EdgeS005G014082F03LogH6 q11EdgeS005G014082F03LogH5 q11EdgeS005G014082F03LogH6_exact hBridge32
theorem q11EdgeS005G014082F03LogH4_exact : hsum (q11EdgeS005G014082F03LogY ^ 2) 4 2 = q11EdgeS005G014082F03LogH4 := by
  have hBridge1 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge8 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F03LogH4 = N3.frac (211139508065157837652) (1888551112021864173075) := by simp only [q11EdgeS005G014082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42916355403373341241 : Int) * (1 : Int) * (5665653336065592519225 : Int) = (3901486854852121931 : Int) * 5665653336065592519225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH5) = N3.frac (3901486854852121931) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1888551112021864173075 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5665653336065592519225 + (3901486854852121931 : Int) * 9) * (1888551112021864173075 : Int) = (211139508065157837652 : Int) * 9 * 5665653336065592519225 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH5)) = N3.frac (211139508065157837652) (1888551112021864173075) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1888551112021864173075 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1888551112021864173075 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (211139508065157837652 : Int) * 1888551112021864173075 = (211139508065157837652 : Int) * 1888551112021864173075 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH5)) = q11EdgeS005G014082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F03LogY ^ 2) 4 1 q11EdgeS005G014082F03LogH5 q11EdgeS005G014082F03LogH4 q11EdgeS005G014082F03LogH5_exact hBridge32
theorem q11EdgeS005G014082F03LogH3_exact : hsum (q11EdgeS005G014082F03LogY ^ 2) 3 3 = q11EdgeS005G014082F03LogH3 := by
  have hBridge1 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge8 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F03LogH3 = N3.frac (10763305275331783362339450060580841784309799) (74899131357099414975707610678149324654068125) := by simp only [q11EdgeS005G014082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F03LogH4 = N3.frac (211139508065157837652) (1888551112021864173075) := by simp only [q11EdgeS005G014082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1888551112021864173075 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10699875908157059282243944382592760664866875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42916355403373341241 : Int) * (211139508065157837652 : Int) * (10699875908157059282243944382592760664866875 : Int) = (9061338167817725727929382569725874206132 : Int) * 5665653336065592519225 * 1888551112021864173075 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH4) = N3.frac (9061338167817725727929382569725874206132) (10699875908157059282243944382592760664866875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10699875908157059282243944382592760664866875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (74899131357099414975707610678149324654068125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10699875908157059282243944382592760664866875 + (9061338167817725727929382569725874206132 : Int) * 7) * (74899131357099414975707610678149324654068125 : Int) = (10763305275331783362339450060580841784309799 : Int) * 7 * 10699875908157059282243944382592760664866875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH4)) = N3.frac (10763305275331783362339450060580841784309799) (74899131357099414975707610678149324654068125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74899131357099414975707610678149324654068125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (74899131357099414975707610678149324654068125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10763305275331783362339450060580841784309799 : Int) * 74899131357099414975707610678149324654068125 = (10763305275331783362339450060580841784309799 : Int) * 74899131357099414975707610678149324654068125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH4)) = q11EdgeS005G014082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F03LogY ^ 2) 3 2 q11EdgeS005G014082F03LogH4 q11EdgeS005G014082F03LogH3 q11EdgeS005G014082F03LogH4_exact hBridge32
theorem q11EdgeS005G014082F03LogH2_exact : hsum (q11EdgeS005G014082F03LogY ^ 2) 2 4 = q11EdgeS005G014082F03LogH2 := by
  have hBridge1 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge8 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F03LogH2 = N3.frac (85332424522864208060117221802269955828347915428053618864391561184) (424352513441765330454242527116276297893853443242307729963522203125) := by simp only [q11EdgeS005G014082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F03LogH3 = N3.frac (10763305275331783362339450060580841784309799) (74899131357099414975707610678149324654068125) := by simp only [q11EdgeS005G014082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (74899131357099414975707610678149324654068125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (424352513441765330454242527116276297893853443242307729963522203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42916355403373341241 : Int) * (10763305275331783362339450060580841784309799 : Int) * (424352513441765330454242527116276297893853443242307729963522203125 : Int) = (461921834511141969268716379014696249577226779592072871687120559 : Int) * 5665653336065592519225 * 74899131357099414975707610678149324654068125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH3) = N3.frac (461921834511141969268716379014696249577226779592072871687120559) (424352513441765330454242527116276297893853443242307729963522203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (424352513441765330454242527116276297893853443242307729963522203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (424352513441765330454242527116276297893853443242307729963522203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 424352513441765330454242527116276297893853443242307729963522203125 + (461921834511141969268716379014696249577226779592072871687120559 : Int) * 5) * (424352513441765330454242527116276297893853443242307729963522203125 : Int) = (85332424522864208060117221802269955828347915428053618864391561184 : Int) * 5 * 424352513441765330454242527116276297893853443242307729963522203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH3)) = N3.frac (85332424522864208060117221802269955828347915428053618864391561184) (424352513441765330454242527116276297893853443242307729963522203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (424352513441765330454242527116276297893853443242307729963522203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (424352513441765330454242527116276297893853443242307729963522203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (85332424522864208060117221802269955828347915428053618864391561184 : Int) * 424352513441765330454242527116276297893853443242307729963522203125 = (85332424522864208060117221802269955828347915428053618864391561184 : Int) * 424352513441765330454242527116276297893853443242307729963522203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH3)) = q11EdgeS005G014082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F03LogY ^ 2) 2 3 q11EdgeS005G014082F03LogH3 q11EdgeS005G014082F03LogH2 q11EdgeS005G014082F03LogH3_exact hBridge32
theorem q11EdgeS005G014082F03LogH1_exact : hsum (q11EdgeS005G014082F03LogY ^ 2) 1 5 = q11EdgeS005G014082F03LogH1 := by
  have hBridge1 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge8 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F03LogH1 = N3.frac (805073567807973750036994243658738726650247445949731125107990287604149374319044667848719) (2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125) := by simp only [q11EdgeS005G014082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F03LogH2 = N3.frac (85332424522864208060117221802269955828347915428053618864391561184) (424352513441765330454242527116276297893853443242307729963522203125) := by simp only [q11EdgeS005G014082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (424352513441765330454242527116276297893853443242307729963522203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42916355403373341241 : Int) * (85332424522864208060117221802269955828347915428053618864391561184 : Int) * (2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 : Int) = (3662156658254771165885032837018843982671622122770506577450206085407936433314361989344 : Int) * 5665653336065592519225 * 424352513441765330454242527116276297893853443242307729963522203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH2) = N3.frac (3662156658254771165885032837018843982671622122770506577450206085407936433314361989344) (2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 + (3662156658254771165885032837018843982671622122770506577450206085407936433314361989344 : Int) * 3) * (2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 : Int) = (805073567807973750036994243658738726650247445949731125107990287604149374319044667848719 : Int) * 3 * 2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH2)) = N3.frac (805073567807973750036994243658738726650247445949731125107990287604149374319044667848719) (2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (805073567807973750036994243658738726650247445949731125107990287604149374319044667848719 : Int) * 2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 = (805073567807973750036994243658738726650247445949731125107990287604149374319044667848719 : Int) * 2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH2)) = q11EdgeS005G014082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F03LogY ^ 2) 1 4 q11EdgeS005G014082F03LogH2 q11EdgeS005G014082F03LogH1 q11EdgeS005G014082F03LogH2_exact hBridge32
theorem q11EdgeS005G014082F03LogH0_exact : hsum (q11EdgeS005G014082F03LogY ^ 2) 0 6 = q11EdgeS005G014082F03LogH0 := by
  have hBridge1 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge8 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F03LogH0 = N3.frac (13656108528786227352768541263290323308069412451213790336871932395527711150154893709573362029904246385053673404) (13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125) := by simp only [q11EdgeS005G014082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F03LogH1 = N3.frac (805073567807973750036994243658738726650247445949731125107990287604149374319044667848719) (2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125) := by simp only [q11EdgeS005G014082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42916355403373341241 : Int) * (805073567807973750036994243658738726650247445949731125107990287604149374319044667848719 : Int) * (13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 : Int) = (34550823361908788278784055928257845466479096964974056991853520979756003278766282120985357708507830551720279 : Int) * 5665653336065592519225 * 2404234233449156936613327632465159648002727471480881855591620244556224313657190917578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH1) = N3.frac (34550823361908788278784055928257845466479096964974056991853520979756003278766282120985357708507830551720279) (13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 + (34550823361908788278784055928257845466479096964974056991853520979756003278766282120985357708507830551720279 : Int) * 1) * (13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 : Int) = (13656108528786227352768541263290323308069412451213790336871932395527711150154893709573362029904246385053673404 : Int) * 1 * 13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH1)) = N3.frac (13656108528786227352768541263290323308069412451213790336871932395527711150154893709573362029904246385053673404) (13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13656108528786227352768541263290323308069412451213790336871932395527711150154893709573362029904246385053673404 : Int) * 13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 = (13656108528786227352768541263290323308069412451213790336871932395527711150154893709573362029904246385053673404 : Int) * 13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082F03LogY ^ 2) * q11EdgeS005G014082F03LogH1)) = q11EdgeS005G014082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F03LogY ^ 2) 0 5 q11EdgeS005G014082F03LogH1 q11EdgeS005G014082F03LogH0 q11EdgeS005G014082F03LogH1_exact hBridge32
theorem q11EdgeS005G014082F03LogP0_exact : (q11EdgeS005G014082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082F03LogP0 := by
  have hBridge1 : q11EdgeS005G014082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082F03LogP1_exact : (q11EdgeS005G014082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082F03LogP1 := by
  have hBridge1 : q11EdgeS005G014082F03LogP1 = N3.frac (42916355403373341241) (5665653336065592519225) := by simp only [q11EdgeS005G014082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge10 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (42916355403373341241 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 1 * 5665653336065592519225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F03LogP0 * (q11EdgeS005G014082F03LogY ^ 2)) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42916355403373341241 : Int) * 5665653336065592519225 = (42916355403373341241 : Int) * 5665653336065592519225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F03LogP0 * (q11EdgeS005G014082F03LogY ^ 2)) = q11EdgeS005G014082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F03LogY ^ 2) 0 q11EdgeS005G014082F03LogP0 q11EdgeS005G014082F03LogP1 q11EdgeS005G014082F03LogP0_exact hBridge19
theorem q11EdgeS005G014082F03LogP2_exact : (q11EdgeS005G014082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082F03LogP2 := by
  have hBridge1 : q11EdgeS005G014082F03LogP2 = N3.frac (1841813561108652183179845533928231420081) (32099627724471177846731833147778281994600625) := by simp only [q11EdgeS005G014082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F03LogP1 = N3.frac (42916355403373341241) (5665653336065592519225) := by simp only [q11EdgeS005G014082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge10 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge9.trans hBridge8
  have hInt11 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32099627724471177846731833147778281994600625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42916355403373341241 : Int) * (42916355403373341241 : Int) * (32099627724471177846731833147778281994600625 : Int) = (1841813561108652183179845533928231420081 : Int) * 5665653336065592519225 * 5665653336065592519225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F03LogP1 * (q11EdgeS005G014082F03LogY ^ 2)) = N3.frac (1841813561108652183179845533928231420081) (32099627724471177846731833147778281994600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32099627724471177846731833147778281994600625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32099627724471177846731833147778281994600625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1841813561108652183179845533928231420081 : Int) * 32099627724471177846731833147778281994600625 = (1841813561108652183179845533928231420081 : Int) * 32099627724471177846731833147778281994600625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F03LogP1 * (q11EdgeS005G014082F03LogY ^ 2)) = q11EdgeS005G014082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F03LogY ^ 2) 1 q11EdgeS005G014082F03LogP1 q11EdgeS005G014082F03LogP2 q11EdgeS005G014082F03LogP1_exact hBridge19
theorem q11EdgeS005G014082F03LogP3_exact : (q11EdgeS005G014082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082F03LogP3 := by
  have hBridge1 : q11EdgeS005G014082F03LogP3 = N3.frac (79043925375291600752253043142611997177252660570951232860521) (181865362903613713051818225906975556240222904246703312841509515625) := by simp only [q11EdgeS005G014082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F03LogP2 = N3.frac (1841813561108652183179845533928231420081) (32099627724471177846731833147778281994600625) := by simp only [q11EdgeS005G014082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge10 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge9.trans hBridge8
  have hInt11 : (32099627724471177846731833147778281994600625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (181865362903613713051818225906975556240222904246703312841509515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1841813561108652183179845533928231420081 : Int) * (42916355403373341241 : Int) * (181865362903613713051818225906975556240222904246703312841509515625 : Int) = (79043925375291600752253043142611997177252660570951232860521 : Int) * 32099627724471177846731833147778281994600625 * 5665653336065592519225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F03LogP2 * (q11EdgeS005G014082F03LogY ^ 2)) = N3.frac (79043925375291600752253043142611997177252660570951232860521) (181865362903613713051818225906975556240222904246703312841509515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181865362903613713051818225906975556240222904246703312841509515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (181865362903613713051818225906975556240222904246703312841509515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (79043925375291600752253043142611997177252660570951232860521 : Int) * 181865362903613713051818225906975556240222904246703312841509515625 = (79043925375291600752253043142611997177252660570951232860521 : Int) * 181865362903613713051818225906975556240222904246703312841509515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F03LogP2 * (q11EdgeS005G014082F03LogY ^ 2)) = q11EdgeS005G014082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F03LogY ^ 2) 2 q11EdgeS005G014082F03LogP2 q11EdgeS005G014082F03LogP3 q11EdgeS005G014082F03LogP2_exact hBridge19
theorem q11EdgeS005G014082F03LogP4_exact : (q11EdgeS005G014082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082F03LogP4 := by
  have hBridge1 : q11EdgeS005G014082F03LogP4 = N3.frac (3392277193883734849837596509458351169263497271197912012491242265571589890046561) (1030386100049638687119997556770782706286883202063235080967837247666953277281653250390625) := by simp only [q11EdgeS005G014082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F03LogP3 = N3.frac (79043925375291600752253043142611997177252660570951232860521) (181865362903613713051818225906975556240222904246703312841509515625) := by simp only [q11EdgeS005G014082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge10 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge9.trans hBridge8
  have hInt11 : (181865362903613713051818225906975556240222904246703312841509515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1030386100049638687119997556770782706286883202063235080967837247666953277281653250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (79043925375291600752253043142611997177252660570951232860521 : Int) * (42916355403373341241 : Int) * (1030386100049638687119997556770782706286883202063235080967837247666953277281653250390625 : Int) = (3392277193883734849837596509458351169263497271197912012491242265571589890046561 : Int) * 181865362903613713051818225906975556240222904246703312841509515625 * 5665653336065592519225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F03LogP3 * (q11EdgeS005G014082F03LogY ^ 2)) = N3.frac (3392277193883734849837596509458351169263497271197912012491242265571589890046561) (1030386100049638687119997556770782706286883202063235080967837247666953277281653250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1030386100049638687119997556770782706286883202063235080967837247666953277281653250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1030386100049638687119997556770782706286883202063235080967837247666953277281653250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3392277193883734849837596509458351169263497271197912012491242265571589890046561 : Int) * 1030386100049638687119997556770782706286883202063235080967837247666953277281653250390625 = (3392277193883734849837596509458351169263497271197912012491242265571589890046561 : Int) * 1030386100049638687119997556770782706286883202063235080967837247666953277281653250390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F03LogP3 * (q11EdgeS005G014082F03LogY ^ 2)) = q11EdgeS005G014082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F03LogY ^ 2) 3 q11EdgeS005G014082F03LogP3 q11EdgeS005G014082F03LogP4 q11EdgeS005G014082F03LogP3_exact hBridge19
theorem q11EdgeS005G014082F03LogP5_exact : (q11EdgeS005G014082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082F03LogP5 := by
  have hBridge1 : q11EdgeS005G014082F03LogP5 = N3.frac (145584173679472379654027679809780166735791307708796902606826270521597550550060053037812119631522201) (5837810445181850813352753088869456626829828580392349834234319517663409348661197468908161430941030809072265625) := by simp only [q11EdgeS005G014082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F03LogP4 = N3.frac (3392277193883734849837596509458351169263497271197912012491242265571589890046561) (1030386100049638687119997556770782706286883202063235080967837247666953277281653250390625) := by simp only [q11EdgeS005G014082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge10 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge9.trans hBridge8
  have hInt11 : (1030386100049638687119997556770782706286883202063235080967837247666953277281653250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5837810445181850813352753088869456626829828580392349834234319517663409348661197468908161430941030809072265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3392277193883734849837596509458351169263497271197912012491242265571589890046561 : Int) * (42916355403373341241 : Int) * (5837810445181850813352753088869456626829828580392349834234319517663409348661197468908161430941030809072265625 : Int) = (145584173679472379654027679809780166735791307708796902606826270521597550550060053037812119631522201 : Int) * 1030386100049638687119997556770782706286883202063235080967837247666953277281653250390625 * 5665653336065592519225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F03LogP4 * (q11EdgeS005G014082F03LogY ^ 2)) = N3.frac (145584173679472379654027679809780166735791307708796902606826270521597550550060053037812119631522201) (5837810445181850813352753088869456626829828580392349834234319517663409348661197468908161430941030809072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5837810445181850813352753088869456626829828580392349834234319517663409348661197468908161430941030809072265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5837810445181850813352753088869456626829828580392349834234319517663409348661197468908161430941030809072265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (145584173679472379654027679809780166735791307708796902606826270521597550550060053037812119631522201 : Int) * 5837810445181850813352753088869456626829828580392349834234319517663409348661197468908161430941030809072265625 = (145584173679472379654027679809780166735791307708796902606826270521597550550060053037812119631522201 : Int) * 5837810445181850813352753088869456626829828580392349834234319517663409348661197468908161430941030809072265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F03LogP4 * (q11EdgeS005G014082F03LogY ^ 2)) = q11EdgeS005G014082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F03LogY ^ 2) 4 q11EdgeS005G014082F03LogP4 q11EdgeS005G014082F03LogP5 q11EdgeS005G014082F03LogP4_exact hBridge19
theorem q11EdgeS005G014082F03LogP6_exact : (q11EdgeS005G014082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082F03LogP6 := by
  have hBridge1 : q11EdgeS005G014082F03LogP6 = N3.frac (6247942138734667426825851841561270915562352133455188747757148501818091321648570325988694376472822776668874964240391441) (33075010224063114881183835240833463749994073368118700209171559045484546267493030478255385411828464741117463876544764887422119140625) := by simp only [q11EdgeS005G014082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F03LogP5 = N3.frac (145584173679472379654027679809780166735791307708796902606826270521597550550060053037812119631522201) (5837810445181850813352753088869456626829828580392349834234319517663409348661197468908161430941030809072265625) := by simp only [q11EdgeS005G014082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge10 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge9.trans hBridge8
  have hInt11 : (5837810445181850813352753088869456626829828580392349834234319517663409348661197468908161430941030809072265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33075010224063114881183835240833463749994073368118700209171559045484546267493030478255385411828464741117463876544764887422119140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (145584173679472379654027679809780166735791307708796902606826270521597550550060053037812119631522201 : Int) * (42916355403373341241 : Int) * (33075010224063114881183835240833463749994073368118700209171559045484546267493030478255385411828464741117463876544764887422119140625 : Int) = (6247942138734667426825851841561270915562352133455188747757148501818091321648570325988694376472822776668874964240391441 : Int) * 5837810445181850813352753088869456626829828580392349834234319517663409348661197468908161430941030809072265625 * 5665653336065592519225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F03LogP5 * (q11EdgeS005G014082F03LogY ^ 2)) = N3.frac (6247942138734667426825851841561270915562352133455188747757148501818091321648570325988694376472822776668874964240391441) (33075010224063114881183835240833463749994073368118700209171559045484546267493030478255385411828464741117463876544764887422119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33075010224063114881183835240833463749994073368118700209171559045484546267493030478255385411828464741117463876544764887422119140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33075010224063114881183835240833463749994073368118700209171559045484546267493030478255385411828464741117463876544764887422119140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6247942138734667426825851841561270915562352133455188747757148501818091321648570325988694376472822776668874964240391441 : Int) * 33075010224063114881183835240833463749994073368118700209171559045484546267493030478255385411828464741117463876544764887422119140625 = (6247942138734667426825851841561270915562352133455188747757148501818091321648570325988694376472822776668874964240391441 : Int) * 33075010224063114881183835240833463749994073368118700209171559045484546267493030478255385411828464741117463876544764887422119140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F03LogP5 * (q11EdgeS005G014082F03LogY ^ 2)) = q11EdgeS005G014082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F03LogY ^ 2) 5 q11EdgeS005G014082F03LogP5 q11EdgeS005G014082F03LogP6 q11EdgeS005G014082F03LogP5_exact hBridge19
def q11EdgeS005G014082F03LogPositive : QI := ⟨((3240367669701 : Rat) / 1099511627776), ((3240367669703 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G014082F03LogPositive_exact : logPos q11EdgeS005G014082F03LogArgument q11EdgeS005G014082F03LogK = q11EdgeS005G014082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082F03LogArgument q11EdgeS005G014082F03LogK q11EdgeS005G014082F03LogDown q11EdgeS005G014082F03LogUp q11EdgeS005G014082F03LogY q11EdgeS005G014082F03LogH0 q11EdgeS005G014082F03LogP6 q11EdgeS005G014082F03LogPositive
    q11EdgeS005G014082F03LogDown_exact q11EdgeS005G014082F03LogUp_exact q11EdgeS005G014082F03LogY_exact q11EdgeS005G014082F03LogH0_exact q11EdgeS005G014082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F03LogDown = N3.frac (40910795947) (34359738368) := by simp only [q11EdgeS005G014082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082F03LogUp = N3.frac (1309145470305) (1099511627776) := by simp only [q11EdgeS005G014082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082F03LogY = N3.frac (6551057579) (75270534315) := by simp only [q11EdgeS005G014082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082F03LogH0 = N3.frac (13656108528786227352768541263290323308069412451213790336871932395527711150154893709573362029904246385053673404) (13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125) := by simp only [q11EdgeS005G014082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082F03LogP6 = N3.frac (6247942138734667426825851841561270915562352133455188747757148501818091321648570325988694376472822776668874964240391441) (33075010224063114881183835240833463749994073368118700209171559045484546267493030478255385411828464741117463876544764887422119140625) := by simp only [q11EdgeS005G014082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 34359738368 < (40910795947 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (75270534315 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 75270534315 ≤ (6551057579 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G014082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6551057579 : Int) * (13656108528786227352768541263290323308069412451213790336871932395527711150154893709573362029904246385053673404 : Int) * (1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375 : Int) = (89461953277151554370171458875652306984688476296601068935681835872097437834745023460039998182515037925089219475064928916 : Int) * 75270534315 * 13621557705424318564489757207362065462602933354248816279880078874547955146876127427452376672195738554501953125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogH0) = N3.frac (89461953277151554370171458875652306984688476296601068935681835872097437834745023460039998182515037925089219475064928916) (1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (89461953277151554370171458875652306984688476296601068935681835872097437834745023460039998182515037925089219475064928916 : Int) * (1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375 : Int) = (178923906554303108740342917751304613969376952593202137871363671744194875669490046920079996365030075850178438950129857832 : Int) * 1 * 1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogH0)) = N3.frac (178923906554303108740342917751304613969376952593202137871363671744194875669490046920079996365030075850178438950129857832) (1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (33075010224063114881183835240833463749994073368118700209171559045484546267493030478255385411828464741117463876544764887422119140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2489573692039318527389935018318461522394237480501606251087645512855193185629539319636862848974584862190049656165235649092313730664432373046875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6551057579 : Int) * (6247942138734667426825851841561270915562352133455188747757148501818091321648570325988694376472822776668874964240391441 : Int) * (2489573692039318527389935018318461522394237480501606251087645512855193185629539319636862848974584862190049656165235649092313730664432373046875 : Int) = (40930628701111212516551924619791071024267015990938433702869986944263902431999993408582736963306964938620457707890370327489781339 : Int) * 75270534315 * 33075010224063114881183835240833463749994073368118700209171559045484546267493030478255385411828464741117463876544764887422119140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogP6) = N3.frac (40930628701111212516551924619791071024267015990938433702869986944263902431999993408582736963306964938620457707890370327489781339) (2489573692039318527389935018318461522394237480501606251087645512855193185629539319636862848974584862190049656165235649092313730664432373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (75270534315 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (6551057579 : Int) * (6551057579 : Int) * (5665653336065592519225 : Int) = (42916355403373341241 : Int) * 75270534315 * 75270534315 := by decide +kernel
  have hBridge36 : (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) = N3.frac (42916355403373341241) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G014082F03LogY ^ 2) = (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogY) := pow_two q11EdgeS005G014082F03LogY
  have hBridge38 : (q11EdgeS005G014082F03LogY ^ 2) = N3.frac (42916355403373341241) (5665653336065592519225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5665653336065592519225 - (42916355403373341241 : Int) * 1) * (5665653336065592519225 : Int) = (5622736980662219177984 : Int) * 1 * 5665653336065592519225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G014082F03LogY ^ 2)) = N3.frac (5622736980662219177984) (5665653336065592519225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2489573692039318527389935018318461522394237480501606251087645512855193185629539319636862848974584862190049656165235649092313730664432373046875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5665653336065592519225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2470715596947209846291790976241771877616760852182011059055546603294436558238566693487780796325276860502772981992720406688216750489600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5622736980662219177984 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (40930628701111212516551924619791071024267015990938433702869986944263902431999993408582736963306964938620457707890370327489781339 : Int) * 5665653336065592519225 * (2470715596947209846291790976241771877616760852182011059055546603294436558238566693487780796325276860502772981992720406688216750489600000000000 : Int) = (40930628701111212516551924619791071024267015990938433702869986944263902431999993408582736963306964938620457707890370327489781339 : Int) * 2489573692039318527389935018318461522394237480501606251087645512855193185629539319636862848974584862190049656165235649092313730664432373046875 * (5622736980662219177984 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogP6) / ((1 : Rat) - (q11EdgeS005G014082F03LogY ^ 2))) = N3.frac (40930628701111212516551924619791071024267015990938433702869986944263902431999993408582736963306964938620457707890370327489781339) (2470715596947209846291790976241771877616760852182011059055546603294436558238566693487780796325276860502772981992720406688216750489600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2470715596947209846291790976241771877616760852182011059055546603294436558238566693487780796325276860502772981992720406688216750489600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (40930628701111212516551924619791071024267015990938433702869986944263902431999993408582736963306964938620457707890370327489781339 : Int) * (1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000 : Int) = (40930628701111212516551924619791071024267015990938433702869986944263902431999993408582736963306964938620457707890370327489781339 : Int) * 1 * 2470715596947209846291790976241771877616760852182011059055546603294436558238566693487780796325276860502772981992720406688216750489600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogP6) / ((1 : Rat) - (q11EdgeS005G014082F03LogY ^ 2)))) = N3.frac (40930628701111212516551924619791071024267015990938433702869986944263902431999993408582736963306964938620457707890370327489781339) (1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G014082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G014082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G014082F03LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G014082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1309145470305 : Int) * 34359738368 - (40910795947 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge70 : (q11EdgeS005G014082F03LogUp - q11EdgeS005G014082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1309145470304 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40910795947 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 34359738368 * (1309145470304 : Int) = (1 : Int) * 1099511627776 * (40910795947 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G014082F03LogUp - q11EdgeS005G014082F03LogDown) / q11EdgeS005G014082F03LogDown) = N3.frac (1) (1309145470304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((178923906554303108740342917751304613969376952593202137871363671744194875669490046920079996365030075850178438950129857832 : Int) * 1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000 - (40930628701111212516551924619791071024267015990938433702869986944263902431999993408582736963306964938620457707890370327489781339 : Int) * 1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375) * (1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000 : Int) = (215580442737265778649162597940918708554334232238666834295283402358909597296392453808115931576549664212617087274313493088450184583292901155237 : Int) * 1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375 * 1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogP6) / ((1 : Rat) - (q11EdgeS005G014082F03LogY ^ 2))))) = N3.frac (215580442737265778649162597940918708554334232238666834295283402358909597296392453808115931576549664212617087274313493088450184583292901155237) (1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G014082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (12064041000718798077596635626180526746175590098544975874294661148898616007024251433045804669557015920423696201136330110782308352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((215580442737265778649162597940918708554334232238666834295283402358909597296392453808115931576549664212617087274313493088450184583292901155237 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000) * (12064041000718798077596635626180526746175590098544975874294661148898616007024251433045804669557015920423696201136330110782308352000000000000000000000 : Int) = (35553901784337375245390291978487821049010106862424559401975704583510666235389279841691569470837907570118883330430024229629634169665623330204684731261 : Int) * 1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogP6) / ((1 : Rat) - (q11EdgeS005G014082F03LogY ^ 2))))) + ((q11EdgeS005G014082F03LogK : Rat) * L2.lo)) = N3.frac (35553901784337375245390291978487821049010106862424559401975704583510666235389279841691569470837907570118883330430024229629634169665623330204684731261) (12064041000718798077596635626180526746175590098544975874294661148898616007024251433045804669557015920423696201136330110782308352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (247071559694720984629179097624177187761676085218201105905554660329443655823856669348778079632527686050277298199272040668821675048960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((178923906554303108740342917751304613969376952593202137871363671744194875669490046920079996365030075850178438950129857832 : Int) * 1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000 + (40930628701111212516551924619791071024267015990938433702869986944263902431999993408582736963306964938620457707890370327489781339 : Int) * 1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375) * (247071559694720984629179097624177187761676085218201105905554660329443655823856669348778079632527686050277298199272040668821675048960000000000 : Int) = (43116088547469527981312964073190362480714762876143073665453055845263067454056196322595986312673365937308740240838146800773193064789576143583 : Int) * 1025301926689893832143917810342764919032130444260643576842844121011568437996020414582366791332814845263407760429833984375 * 1235357798473604923145895488120885938808380426091005529527773301647218279119283346743890398162638430251386490996360203344108375244800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogP6) / ((1 : Rat) - (q11EdgeS005G014082F03LogY ^ 2))))) = N3.frac (43116088547469527981312964073190362480714762876143073665453055845263067454056196322595986312673365937308740240838146800773193064789576143583) (247071559694720984629179097624177187761676085218201105905554660329443655823856669348778079632527686050277298199272040668821675048960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (247071559694720984629179097624177187761676085218201105905554660329443655823856669348778079632527686050277298199272040668821675048960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1309145470304 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (35295937099245854947025585374882455394525155031171586557936380047063379403408095621254011376075383721468185457038862952688810721280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((43116088547469527981312964073190362480714762876143073665453055845263067454056196322595986312673365937308740240838146800773193064789576143583 : Int) * 1309145470304 + (1 : Int) * 247071559694720984629179097624177187761676085218201105905554660329443655823856669348778079632527686050277298199272040668821675048960000000000) * (35295937099245854947025585374882455394525155031171586557936380047063379403408095621254011376075383721468185457038862952688810721280000000000 : Int) = (6159441221094036476373232930105379786392317793800800859746183988481167667506215104527133012782601012679111234479100380742448437004225163369 : Int) * 247071559694720984629179097624177187761676085218201105905554660329443655823856669348778079632527686050277298199272040668821675048960000000000 * 1309145470304 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogP6) / ((1 : Rat) - (q11EdgeS005G014082F03LogY ^ 2))))) + ((q11EdgeS005G014082F03LogUp - q11EdgeS005G014082F03LogDown) / q11EdgeS005G014082F03LogDown)) = N3.frac (6159441221094036476373232930105379786392317793800800859746183988481167667506215104527133012782601012679111234479100380742448437004225163369) (35295937099245854947025585374882455394525155031171586557936380047063379403408095621254011376075383721468185457038862952688810721280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G014082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (35295937099245854947025585374882455394525155031171586557936380047063379403408095621254011376075383721468185457038862952688810721280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1723434428674114011085233660882932392310798585506425124899237306985516572432035919006543524222430845774813743019475730111758336000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((6159441221094036476373232930105379786392317793800800859746183988481167667506215104527133012782601012679111234479100380742448437004225163369 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 35295937099245854947025585374882455394525155031171586557936380047063379403408095621254011376075383721468185457038862952688810721280000000000) * (1723434428674114011085233660882932392310798585506425124899237306985516572432035919006543524222430845774813743019475730111758336000000000000000000000 : Int) = (5079128826335341410654028856590146315681662130593079830236298421168788386841934185053207743863169977397183343416769050045501668037946776491370186917 : Int) * 35295937099245854947025585374882455394525155031171586557936380047063379403408095621254011376075383721468185457038862952688810721280000000000 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogP6) / ((1 : Rat) - (q11EdgeS005G014082F03LogY ^ 2))))) + ((q11EdgeS005G014082F03LogUp - q11EdgeS005G014082F03LogDown) / q11EdgeS005G014082F03LogDown)) + ((q11EdgeS005G014082F03LogK : Rat) * L2.hi)) = N3.frac (5079128826335341410654028856590146315681662130593079830236298421168788386841934185053207743863169977397183343416769050045501668037946776491370186917) (1723434428674114011085233660882932392310798585506425124899237306985516572432035919006543524222430845774813743019475730111758336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12064041000718798077596635626180526746175590098544975874294661148898616007024251433045804669557015920423696201136330110782308352000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3240367669701 : Int) * 12064041000718798077596635626180526746175590098544975874294661148898616007024251433045804669557015920423696201136330110782308352000000000000000000000 ≤ (35553901784337375245390291978487821049010106862424559401975704583510666235389279841691569470837907570118883330430024229629634169665623330204684731261 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (35553901784337375245390291978487821049010106862424559401975704583510666235389279841691569470837907570118883330430024229629634169665623330204684731261 : Int) * 1099511627776 < ((3240367669701 : Int)+1) * 12064041000718798077596635626180526746175590098544975874294661148898616007024251433045804669557015920423696201136330110782308352000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogP6) / ((1 : Rat) - (q11EdgeS005G014082F03LogY ^ 2))))) + ((q11EdgeS005G014082F03LogK : Rat) * L2.lo))) = N3.frac (3240367669701) 1099511627776 := root129_rdn_cert (3240367669701 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1723434428674114011085233660882932392310798585506425124899237306985516572432035919006543524222430845774813743019475730111758336000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3240367669703 : Int)-1) * 1723434428674114011085233660882932392310798585506425124899237306985516572432035919006543524222430845774813743019475730111758336000000000000000000000 < (5079128826335341410654028856590146315681662130593079830236298421168788386841934185053207743863169977397183343416769050045501668037946776491370186917 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (5079128826335341410654028856590146315681662130593079830236298421168788386841934185053207743863169977397183343416769050045501668037946776491370186917 : Int) * 1099511627776 ≤ (3240367669703 : Int) * 1723434428674114011085233660882932392310798585506425124899237306985516572432035919006543524222430845774813743019475730111758336000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogP6) / ((1 : Rat) - (q11EdgeS005G014082F03LogY ^ 2))))) + ((q11EdgeS005G014082F03LogUp - q11EdgeS005G014082F03LogDown) / q11EdgeS005G014082F03LogDown)) + ((q11EdgeS005G014082F03LogK : Rat) * L2.hi))) = N3.frac (3240367669703) 1099511627776 := root129_rup_cert (3240367669703 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G014082F03LogPositive.lo = N3.frac (3240367669701) (1099511627776) := by simp only [q11EdgeS005G014082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G014082F03LogPositive.hi = N3.frac (3240367669703) (1099511627776) := by simp only [q11EdgeS005G014082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3240367669701 : Int) * 1099511627776 = (3240367669701 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogP6) / ((1 : Rat) - (q11EdgeS005G014082F03LogY ^ 2))))) + ((q11EdgeS005G014082F03LogK : Rat) * L2.lo))) = q11EdgeS005G014082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3240367669703 : Int) * 1099511627776 = (3240367669703 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082F03LogY * q11EdgeS005G014082F03LogP6) / ((1 : Rat) - (q11EdgeS005G014082F03LogY ^ 2))))) + ((q11EdgeS005G014082F03LogUp - q11EdgeS005G014082F03LogDown) / q11EdgeS005G014082F03LogDown)) + ((q11EdgeS005G014082F03LogK : Rat) * L2.hi))) = q11EdgeS005G014082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G014082F03LogValue : QI := ⟨((3240367669701 : Rat) / 1099511627776), ((3240367669703 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G014082F03LogValue_exact : logI q11EdgeS005G014082F03LogArgument = q11EdgeS005G014082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082F03LogArgument q11EdgeS005G014082F03LogK q11EdgeS005G014082F03LogPositive q11EdgeS005G014082F03LogValue q11EdgeS005G014082F03LogK_exact q11EdgeS005G014082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F03LogArgument = N3.frac (987408834900256898798449628021068595409001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830923299199166392004419872000025000000 < (987408834900256898798449628021068595409001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082F03LogPositive.lo = N3.frac (3240367669701) (1099511627776) := by simp only [q11EdgeS005G014082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082F03LogPositive.hi = N3.frac (3240367669703) (1099511627776) := by simp only [q11EdgeS005G014082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082F03LogValue.lo = N3.frac (3240367669701) (1099511627776) := by simp only [q11EdgeS005G014082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082F03LogValue.hi = N3.frac (3240367669703) (1099511627776) := by simp only [q11EdgeS005G014082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3240367669701 : Int) * 1099511627776 = (3240367669701 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082F03LogPositive.lo = q11EdgeS005G014082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3240367669703 : Int) * 1099511627776 = (3240367669703 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082F03LogPositive.hi = q11EdgeS005G014082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082F03AtanMagnitude : Rat := ((962363436445522576749 : Rat) / 247518587368750000000)
def q11EdgeS005G014082F03AtanReduced : Rat := ((247518587368750000000 : Rat) / 962363436445522576749)
def q11EdgeS005G014082F03AtanRatio : Rat := ((27710913029477423251 : Rat) / 4096972333150840306996)
def q11EdgeS005G014082F03AtanDown : Rat := ((116200409 : Rat) / 17179869184)
def q11EdgeS005G014082F03AtanUp : Rat := ((7436826177 : Rat) / 1099511627776)
def q11EdgeS005G014082F03AtanIndex : Nat := 1
theorem q11EdgeS005G014082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082F03AtanArgument = q11EdgeS005G014082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082F03AtanArgument = N3.frac (962363436445522576749) (247518587368750000000) := by simp only [q11EdgeS005G014082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 247518587368750000000 ≤ (962363436445522576749 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G014082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082F03AtanMagnitude = N3.frac (962363436445522576749) (247518587368750000000) := by simp only [q11EdgeS005G014082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (962363436445522576749 : Int) * 247518587368750000000 = (962363436445522576749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082F03AtanArgument = q11EdgeS005G014082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082F03AtanMagnitude = q11EdgeS005G014082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G014082F03AtanMagnitude = N3.frac (962363436445522576749) (247518587368750000000) := by simp only [q11EdgeS005G014082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 247518587368750000000 < (962363436445522576749 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G014082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (962363436445522576749 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (962363436445522576749 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 247518587368750000000 * (962363436445522576749 : Int) = (247518587368750000000 : Int) * 1 * (962363436445522576749 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G014082F03AtanMagnitude) = N3.frac (247518587368750000000) (962363436445522576749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G014082F03AtanReduced = N3.frac (247518587368750000000) (962363436445522576749) := by simp only [q11EdgeS005G014082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (962363436445522576749 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (962363436445522576749 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (247518587368750000000 : Int) * 962363436445522576749 = (247518587368750000000 : Int) * 962363436445522576749 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G014082F03AtanMagnitude) = q11EdgeS005G014082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G014082F03AtanIndex_exact : atIdx q11EdgeS005G014082F03AtanReduced = q11EdgeS005G014082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G014082F03AtanReduced = N3.frac (247518587368750000000) (962363436445522576749) := by simp only [q11EdgeS005G014082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (962363436445522576749 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 962363436445522576749 ≤ (247518587368750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (962363436445522576749 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (247518587368750000000 : Int) * 8 < (3 : Int) * 962363436445522576749 := by decide +kernel
  have hBridge25 : q11EdgeS005G014082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G014082F03AtanIndex]
theorem q11EdgeS005G014082F03AtanRatio_exact : (q11EdgeS005G014082F03AtanReduced - (q11EdgeS005G014082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082F03AtanReduced * ((q11EdgeS005G014082F03AtanIndex : Rat) / 4)) = q11EdgeS005G014082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G014082F03AtanReduced = N3.frac (247518587368750000000) (962363436445522576749) := by simp only [q11EdgeS005G014082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G014082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G014082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G014082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (962363436445522576749 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3849453745782090306996 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((247518587368750000000 : Int) * 4 - (1 : Int) * 962363436445522576749) * (3849453745782090306996 : Int) = (27710913029477423251 : Int) * 962363436445522576749 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082F03AtanReduced - ((q11EdgeS005G014082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (27710913029477423251) (3849453745782090306996) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (962363436445522576749 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (962363436445522576749 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (247518587368750000000 : Int) * (1 : Int) * (962363436445522576749 : Int) = (61879646842187500000 : Int) * 962363436445522576749 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F03AtanReduced * ((q11EdgeS005G014082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (61879646842187500000) (962363436445522576749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (962363436445522576749 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (962363436445522576749 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 962363436445522576749 + (61879646842187500000 : Int) * 1) * (962363436445522576749 : Int) = (1024243083287710076749 : Int) * 1 * 962363436445522576749 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082F03AtanReduced * ((q11EdgeS005G014082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1024243083287710076749) (962363436445522576749) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3849453745782090306996 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (962363436445522576749 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4096972333150840306996 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1024243083287710076749 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (27710913029477423251 : Int) * 962363436445522576749 * (4096972333150840306996 : Int) = (27710913029477423251 : Int) * 3849453745782090306996 * (1024243083287710076749 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082F03AtanReduced - ((q11EdgeS005G014082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082F03AtanReduced * ((q11EdgeS005G014082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27710913029477423251) (4096972333150840306996) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082F03AtanRatio = N3.frac (27710913029477423251) (4096972333150840306996) := by simp only [q11EdgeS005G014082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4096972333150840306996 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4096972333150840306996 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (27710913029477423251 : Int) * 4096972333150840306996 = (27710913029477423251 : Int) * 4096972333150840306996 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082F03AtanReduced - ((q11EdgeS005G014082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082F03AtanReduced * ((q11EdgeS005G014082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082F03AtanDown_exact : rdn q11EdgeS005G014082F03AtanRatio = q11EdgeS005G014082F03AtanDown := by
  have hBridge1 : q11EdgeS005G014082F03AtanRatio = N3.frac (27710913029477423251) (4096972333150840306996) := by simp only [q11EdgeS005G014082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4096972333150840306996 : Nat) := by decide +kernel
  have hInt3 : (7436826176 : Int) * 4096972333150840306996 ≤ (27710913029477423251 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (27710913029477423251 : Int) * 1099511627776 < ((7436826176 : Int)+1) * 4096972333150840306996 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082F03AtanRatio) = N3.frac (7436826176) 1099511627776 := root129_rdn_cert (7436826176 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7436826176 : Int) * 17179869184 = (116200409 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082F03AtanRatio) = q11EdgeS005G014082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082F03AtanUp_exact : rup q11EdgeS005G014082F03AtanRatio = q11EdgeS005G014082F03AtanUp := by
  have hBridge1 : q11EdgeS005G014082F03AtanRatio = N3.frac (27710913029477423251) (4096972333150840306996) := by simp only [q11EdgeS005G014082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4096972333150840306996 : Nat) := by decide +kernel
  have hInt3 : ((7436826177 : Int)-1) * 4096972333150840306996 < (27710913029477423251 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (27710913029477423251 : Int) * 1099511627776 ≤ (7436826177 : Int) * 4096972333150840306996 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082F03AtanRatio) = N3.frac (7436826177) 1099511627776 := root129_rup_cert (7436826177 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082F03AtanUp = N3.frac (7436826177) (1099511627776) := by simp only [q11EdgeS005G014082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7436826177 : Int) * 1099511627776 = (7436826177 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082F03AtanRatio) = q11EdgeS005G014082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082F03AtanH0 : Rat := ((7760597188203833885635870001101765098685261352431375376516615044101882802133689896354528482909870563078453 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS005G014082F03AtanH1 : Rat := ((8764535089447114549803585353080314804583184907718742506822276360603272507627082824827 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS005G014082F03AtanH2 : Rat := ((17817146818296463432212016655157240999365538917597484523125107413 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS005G014082F03AtanH3 : Rat := ((8623809454870321173844482502532324790967135 : Rat) / (693 * 2 ^ 136))
def q11EdgeS005G014082F03AtanH4 : Rat := ((3246505434157415178887 : Rat) / (99 * 2 ^ 68))
def q11EdgeS005G014082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082F03AtanP1 : Rat := ((13502535051767281 : Rat) / (1 * 2 ^ 68))
def q11EdgeS005G014082F03AtanP2 : Rat := ((182318452824204049794521382132961 : Rat) / (1 * 2 ^ 136))
def q11EdgeS005G014082F03AtanP3 : Rat := ((2461761299842794608328082417549661205520371449041 : Rat) / (1 * 2 ^ 204))
def q11EdgeS005G014082F03AtanP4 : Rat := ((33240018240211517660648428640453697366133651784648638961882627521 : Rat) / (1 * 2 ^ 272))
def q11EdgeS005G014082F03AtanP5 : Rat := ((448824511409839789302178664587978312204441966941631345777241423401592002897940401 : Rat) / (1 * 2 ^ 340))
def q11EdgeS005G014082F03AtanP6 : Rat := ((6060268697403685701286175532639114581712027323891296954314444998188435244919730753787030059819681 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS005G014082F03AtanH6_exact : hsum (-q11EdgeS005G014082F03AtanDown ^ 2) 6 0 = q11EdgeS005G014082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge8 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (-13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082F03AtanH5_exact : hsum (-q11EdgeS005G014082F03AtanDown ^ 2) 5 1 = q11EdgeS005G014082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge8 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (-13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-13502535051767281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH6)) = q11EdgeS005G014082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F03AtanDown ^ 2) 5 0 q11EdgeS005G014082F03AtanH6 q11EdgeS005G014082F03AtanH5 q11EdgeS005G014082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_324be9f8d870d5e2 : q11EdgeS005G014082F03AtanH4 = N3.frac (3246505434157415178887) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanH4_exact : hsum (-q11EdgeS005G014082F03AtanDown ^ 2) 4 2 = q11EdgeS005G014082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge8 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (-13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F03AtanH4 = N3.frac (3246505434157415178887) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_324be9f8d870d5e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13502535051767281 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-13502535051767281 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH5) = N3.frac (-13502535051767281) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-13502535051767281 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3246505434157415178887 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH5)) = N3.frac (3246505434157415178887) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3246505434157415178887 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3246505434157415178887 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH5)) = q11EdgeS005G014082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F03AtanDown ^ 2) 4 1 q11EdgeS005G014082F03AtanH5 q11EdgeS005G014082F03AtanH4 q11EdgeS005G014082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ca1bc709467a3a66 : q11EdgeS005G014082F03AtanH3 = N3.frac (8623809454870321173844482502532324790967135) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanH3_exact : hsum (-q11EdgeS005G014082F03AtanDown ^ 2) 3 3 = q11EdgeS005G014082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge8 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (-13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F03AtanH3 = N3.frac (8623809454870321173844482502532324790967135) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_ca1bc709467a3a66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F03AtanH4 = N3.frac (3246505434157415178887) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_324be9f8d870d5e2
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13502535051767281 : Int) * (3246505434157415178887 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-43836053420463453040506888344108596247 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH4) = N3.frac (-43836053420463453040506888344108596247) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-43836053420463453040506888344108596247 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8623809454870321173844482502532324790967135 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH4)) = N3.frac (8623809454870321173844482502532324790967135) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8623809454870321173844482502532324790967135 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8623809454870321173844482502532324790967135 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH4)) = q11EdgeS005G014082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F03AtanDown ^ 2) 3 2 q11EdgeS005G014082F03AtanH4 q11EdgeS005G014082F03AtanH3 q11EdgeS005G014082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9a4aa20fe9e8f482 : q11EdgeS005G014082F03AtanH2 = N3.frac (17817146818296463432212016655157240999365538917597484523125107413) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanH2_exact : hsum (-q11EdgeS005G014082F03AtanDown ^ 2) 2 4 = q11EdgeS005G014082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge8 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (-13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F03AtanH2 = N3.frac (17817146818296463432212016655157240999365538917597484523125107413) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_9a4aa20fe9e8f482
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F03AtanH3 = N3.frac (8623809454870321173844482502532324790967135) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_ca1bc709467a3a66
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13502535051767281 : Int) * (8623809454870321173844482502532324790967135 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-116443289444148599451804944313987480129575493224486939309935 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH3) = N3.frac (-116443289444148599451804944313987480129575493224486939309935) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-116443289444148599451804944313987480129575493224486939309935 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17817146818296463432212016655157240999365538917597484523125107413 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH3)) = N3.frac (17817146818296463432212016655157240999365538917597484523125107413) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17817146818296463432212016655157240999365538917597484523125107413 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17817146818296463432212016655157240999365538917597484523125107413 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH3)) = q11EdgeS005G014082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F03AtanDown ^ 2) 2 3 q11EdgeS005G014082F03AtanH3 q11EdgeS005G014082F03AtanH2 q11EdgeS005G014082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_304cc824ae3c04bf : q11EdgeS005G014082F03AtanH1 = N3.frac (8764535089447114549803585353080314804583184907718742506822276360603272507627082824827) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanH1_exact : hsum (-q11EdgeS005G014082F03AtanDown ^ 2) 1 5 = q11EdgeS005G014082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge8 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (-13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F03AtanH1 = N3.frac (8764535089447114549803585353080314804583184907718742506822276360603272507627082824827) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_304cc824ae3c04bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F03AtanH2 = N3.frac (17817146818296463432212016655157240999365538917597484523125107413) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_9a4aa20fe9e8f482
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13502535051767281 : Int) * (17817146818296463432212016655157240999365538917597484523125107413 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-240576649436531883830671846108387494861573161027598825549159898424560388603954053 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH2) = N3.frac (-240576649436531883830671846108387494861573161027598825549159898424560388603954053) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-240576649436531883830671846108387494861573161027598825549159898424560388603954053 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8764535089447114549803585353080314804583184907718742506822276360603272507627082824827 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH2)) = N3.frac (8764535089447114549803585353080314804583184907718742506822276360603272507627082824827) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8764535089447114549803585353080314804583184907718742506822276360603272507627082824827 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8764535089447114549803585353080314804583184907718742506822276360603272507627082824827 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH2)) = q11EdgeS005G014082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F03AtanDown ^ 2) 1 4 q11EdgeS005G014082F03AtanH2 q11EdgeS005G014082F03AtanH1 q11EdgeS005G014082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8ea6deca3eb29be7 : q11EdgeS005G014082F03AtanH0 = N3.frac (7760597188203833885635870001101765098685261352431375376516615044101882802133689896354528482909870563078453) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanH0_exact : hsum (-q11EdgeS005G014082F03AtanDown ^ 2) 0 6 = q11EdgeS005G014082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge8 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (-13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F03AtanH0 = N3.frac (7760597188203833885635870001101765098685261352431375376516615044101882802133689896354528482909870563078453) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_8ea6deca3eb29be7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F03AtanH1 = N3.frac (8764535089447114549803585353080314804583184907718742506822276360603272507627082824827) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_304cc824ae3c04bf
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13502535051767281 : Int) * (8764535089447114549803585353080314804583184907718742506822276360603272507627082824827 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-118343442257703945667501067894325006240295486685261911847190737656031505567779390212031276248093085387 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH1) = N3.frac (-118343442257703945667501067894325006240295486685261911847190737656031505567779390212031276248093085387) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-118343442257703945667501067894325006240295486685261911847190737656031505567779390212031276248093085387 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7760597188203833885635870001101765098685261352431375376516615044101882802133689896354528482909870563078453 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH1)) = N3.frac (7760597188203833885635870001101765098685261352431375376516615044101882802133689896354528482909870563078453) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7760597188203833885635870001101765098685261352431375376516615044101882802133689896354528482909870563078453 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7760597188203833885635870001101765098685261352431375376516615044101882802133689896354528482909870563078453 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082F03AtanDown ^ 2)) * q11EdgeS005G014082F03AtanH1)) = q11EdgeS005G014082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F03AtanDown ^ 2) 0 5 q11EdgeS005G014082F03AtanH1 q11EdgeS005G014082F03AtanH0 q11EdgeS005G014082F03AtanH1_exact hBridge33
theorem q11EdgeS005G014082F03AtanP0_exact : (q11EdgeS005G014082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G014082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_38dd43156a25069d : q11EdgeS005G014082F03AtanP1 = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanP1_exact : (q11EdgeS005G014082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G014082F03AtanP1 = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_38dd43156a25069d
  have hBridge2 : q11EdgeS005G014082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge10 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13502535051767281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F03AtanP0 * (q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13502535051767281 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (13502535051767281 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F03AtanP0 * (q11EdgeS005G014082F03AtanDown ^ 2)) = q11EdgeS005G014082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F03AtanDown ^ 2) 0 q11EdgeS005G014082F03AtanP0 q11EdgeS005G014082F03AtanP1 q11EdgeS005G014082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0379745bc4cc824e : q11EdgeS005G014082F03AtanP2 = N3.frac (182318452824204049794521382132961) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanP2_exact : (q11EdgeS005G014082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G014082F03AtanP2 = N3.frac (182318452824204049794521382132961) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_0379745bc4cc824e
  have hBridge2 : q11EdgeS005G014082F03AtanP1 = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_38dd43156a25069d
  have hBridge3 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge10 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13502535051767281 : Int) * (13502535051767281 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (182318452824204049794521382132961 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F03AtanP1 * (q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (182318452824204049794521382132961) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182318452824204049794521382132961 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (182318452824204049794521382132961 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F03AtanP1 * (q11EdgeS005G014082F03AtanDown ^ 2)) = q11EdgeS005G014082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F03AtanDown ^ 2) 1 q11EdgeS005G014082F03AtanP1 q11EdgeS005G014082F03AtanP2 q11EdgeS005G014082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f79a8df071d15109 : q11EdgeS005G014082F03AtanP3 = N3.frac (2461761299842794608328082417549661205520371449041) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanP3_exact : (q11EdgeS005G014082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G014082F03AtanP3 = N3.frac (2461761299842794608328082417549661205520371449041) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_f79a8df071d15109
  have hBridge2 : q11EdgeS005G014082F03AtanP2 = N3.frac (182318452824204049794521382132961) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_0379745bc4cc824e
  have hBridge3 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge10 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182318452824204049794521382132961 : Int) * (13502535051767281 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (2461761299842794608328082417549661205520371449041 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F03AtanP2 * (q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (2461761299842794608328082417549661205520371449041) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2461761299842794608328082417549661205520371449041 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (2461761299842794608328082417549661205520371449041 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F03AtanP2 * (q11EdgeS005G014082F03AtanDown ^ 2)) = q11EdgeS005G014082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F03AtanDown ^ 2) 2 q11EdgeS005G014082F03AtanP2 q11EdgeS005G014082F03AtanP3 q11EdgeS005G014082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1a56d9f7ac11be86 : q11EdgeS005G014082F03AtanP4 = N3.frac (33240018240211517660648428640453697366133651784648638961882627521) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanP4_exact : (q11EdgeS005G014082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G014082F03AtanP4 = N3.frac (33240018240211517660648428640453697366133651784648638961882627521) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_1a56d9f7ac11be86
  have hBridge2 : q11EdgeS005G014082F03AtanP3 = N3.frac (2461761299842794608328082417549661205520371449041) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_f79a8df071d15109
  have hBridge3 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge10 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2461761299842794608328082417549661205520371449041 : Int) * (13502535051767281 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (33240018240211517660648428640453697366133651784648638961882627521 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F03AtanP3 * (q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (33240018240211517660648428640453697366133651784648638961882627521) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33240018240211517660648428640453697366133651784648638961882627521 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (33240018240211517660648428640453697366133651784648638961882627521 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F03AtanP3 * (q11EdgeS005G014082F03AtanDown ^ 2)) = q11EdgeS005G014082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F03AtanDown ^ 2) 3 q11EdgeS005G014082F03AtanP3 q11EdgeS005G014082F03AtanP4 q11EdgeS005G014082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5be4b448d33e42de : q11EdgeS005G014082F03AtanP5 = N3.frac (448824511409839789302178664587978312204441966941631345777241423401592002897940401) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanP5_exact : (q11EdgeS005G014082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G014082F03AtanP5 = N3.frac (448824511409839789302178664587978312204441966941631345777241423401592002897940401) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_5be4b448d33e42de
  have hBridge2 : q11EdgeS005G014082F03AtanP4 = N3.frac (33240018240211517660648428640453697366133651784648638961882627521) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_1a56d9f7ac11be86
  have hBridge3 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge10 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33240018240211517660648428640453697366133651784648638961882627521 : Int) * (13502535051767281 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (448824511409839789302178664587978312204441966941631345777241423401592002897940401 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F03AtanP4 * (q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (448824511409839789302178664587978312204441966941631345777241423401592002897940401) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (448824511409839789302178664587978312204441966941631345777241423401592002897940401 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (448824511409839789302178664587978312204441966941631345777241423401592002897940401 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F03AtanP4 * (q11EdgeS005G014082F03AtanDown ^ 2)) = q11EdgeS005G014082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F03AtanDown ^ 2) 4 q11EdgeS005G014082F03AtanP4 q11EdgeS005G014082F03AtanP5 q11EdgeS005G014082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_16781bdd94bf827e : q11EdgeS005G014082F03AtanP6 = N3.frac (6060268697403685701286175532639114581712027323891296954314444998188435244919730753787030059819681) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanP6_exact : (q11EdgeS005G014082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G014082F03AtanP6 = N3.frac (6060268697403685701286175532639114581712027323891296954314444998188435244919730753787030059819681) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_16781bdd94bf827e
  have hBridge2 : q11EdgeS005G014082F03AtanP5 = N3.frac (448824511409839789302178664587978312204441966941631345777241423401592002897940401) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_5be4b448d33e42de
  have hBridge3 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116200409 : Int) * (116200409 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (13502535051767281 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F03AtanDown ^ 2) = (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanDown) := pow_two q11EdgeS005G014082F03AtanDown
  have hBridge10 : (q11EdgeS005G014082F03AtanDown ^ 2) = N3.frac (13502535051767281) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (448824511409839789302178664587978312204441966941631345777241423401592002897940401 : Int) * (13502535051767281 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (6060268697403685701286175532639114581712027323891296954314444998188435244919730753787030059819681 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F03AtanP5 * (q11EdgeS005G014082F03AtanDown ^ 2)) = N3.frac (6060268697403685701286175532639114581712027323891296954314444998188435244919730753787030059819681) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6060268697403685701286175532639114581712027323891296954314444998188435244919730753787030059819681 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (6060268697403685701286175532639114581712027323891296954314444998188435244919730753787030059819681 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F03AtanP5 * (q11EdgeS005G014082F03AtanDown ^ 2)) = q11EdgeS005G014082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F03AtanDown ^ 2) 5 q11EdgeS005G014082F03AtanP5 q11EdgeS005G014082F03AtanP6 q11EdgeS005G014082F03AtanP5_exact hBridge19
def q11EdgeS005G014082F03AtanSeries : QI := ⟨((266159825977464999631592570132387040763074201556865078721112667462466658471124967944446509722893561647304384116039940158887586181094267 : Rat) / (3465 * 2 ^ 442)), ((266159826013254982941877123560413888942979348444040538006919066049077625008127201753932564537743370189208405868689493468210319612765317 : Rat) / (3465 * 2 ^ 442))⟩
def q11EdgeS005G014082F03AtanShifted : QI := ⟨((944751584606955653011844948483747012922040422469587196606875101002794124020846014192904718339038477989766356198359467782178756122741286692193979798667 : Rat) / (330448150634765625 * 2 ^ 442)), ((944751584610368851806113323789224205972157830789065083786372498156031907953708996412554476938403586234382687915159133652148987200350306885233448905589 : Rat) / (330448150634765625 * 2 ^ 442))⟩
def q11EdgeS005G014082F03AtanPositive : QI := ⟨((4950214165510276352337469379234293893062631771133749975566764799403378230201597417067245475832227398032344867823628585062222949190113163120767525655691 : Rat) / (330448150634765625 * 2 ^ 442)), ((4950214165513689551150502013309553553863607002008024317887682615435868366542596555042421919649456749995386026331738492412871814146591838345813626514293 : Rat) / (330448150634765625 * 2 ^ 442))⟩
def q11EdgeS005G014082F03AtanValue : QI := ⟨((1450315224741 : Rat) / 1099511627776), ((1450315224743 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6196d5ba79eb3032 : q11EdgeS005G014082F03AtanSeries.lo = N3.frac (266159825977464999631592570132387040763074201556865078721112667462466658471124967944446509722893561647304384116039940158887586181094267) (((3465 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_530eccd59ef6dd68 : q11EdgeS005G014082F03AtanSeries.hi = N3.frac (266159826013254982941877123560413888942979348444040538006919066049077625008127201753932564537743370189208405868689493468210319612765317) (((3465 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanSeries_exact : atser q11EdgeS005G014082F03AtanRatio = q11EdgeS005G014082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082F03AtanRatio q11EdgeS005G014082F03AtanDown q11EdgeS005G014082F03AtanUp q11EdgeS005G014082F03AtanH0 q11EdgeS005G014082F03AtanP6 q11EdgeS005G014082F03AtanSeries
    q11EdgeS005G014082F03AtanDown_exact q11EdgeS005G014082F03AtanUp_exact q11EdgeS005G014082F03AtanH0_exact q11EdgeS005G014082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F03AtanDown = N3.frac (116200409) (17179869184) := by simp only [q11EdgeS005G014082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082F03AtanUp = N3.frac (7436826177) (1099511627776) := by simp only [q11EdgeS005G014082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082F03AtanH0 = N3.frac (7760597188203833885635870001101765098685261352431375376516615044101882802133689896354528482909870563078453) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_8ea6deca3eb29be7
  have hBridge7 : q11EdgeS005G014082F03AtanP6 = N3.frac (6060268697403685701286175532639114581712027323891296954314444998188435244919730753787030059819681) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_16781bdd94bf827e
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 17179869184 ≤ (116200409 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G014082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (116200409 : Int) * (7760597188203833885635870001101765098685261352431375376516615044101882802133689896354528482909870563078453 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (901784567353535472878947319198855555089152731424418963183759663420191819278000838635563818716276469566776537687277 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanH0) = N3.frac (901784567353535472878947319198855555089152731424418963183759663420191819278000838635563818716276469566776537687277) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (116200409 : Int) * (6060268697403685701286175532639114581712027323891296954314444998188435244919730753787030059819681 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (704205701288205516596905422938457963792801495255344177631792823397500434529687885759931191846341398449529 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanP6) = N3.frac (704205701288205516596905422938457963792801495255344177631792823397500434529687885759931191846341398449529) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (704205701288205516596905422938457963792801495255344177631792823397500434529687885759931191846341398449529 : Int) * 1 * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (54169669329861962815146570995265997214830884250411090587060986415192341117668298904610091680487799880733 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanP6) / (13 : Rat)) = N3.frac (54169669329861962815146570995265997214830884250411090587060986415192341117668298904610091680487799880733) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((901784567353535472878947319198855555089152731424418963183759663420191819278000838635563818716276469566776537687277 : Int) * ((1 * 2 ^ 442 : Nat) : Int) - (54169669329861962815146570995265997214830884250411090587060986415192341117668298904610091680487799880733 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((3465 * 2 ^ 442 : Nat) : Int) : Int) = (266159825977464999631592570132387040763074201556865078721112667462466658471124967944446509722893561647304384116039940158887586181094267 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((1 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanH0) - ((q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanP6) / (13 : Rat))) = N3.frac (266159825977464999631592570132387040763074201556865078721112667462466658471124967944446509722893561647304384116039940158887586181094267) (((3465 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((901784567353535472878947319198855555089152731424418963183759663420191819278000838635563818716276469566776537687277 : Int) * ((1 * 2 ^ 442 : Nat) : Int) + (54169669329861962815146570995265997214830884250411090587060986415192341117668298904610091680487799880733 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((3465 * 2 ^ 442 : Nat) : Int) : Int) = (266159825977464999631592570507782849219017603865830815718306028161244686326473825712779145580176485592745695524987875504668039354573957 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((1 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanH0) + ((q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanP6) / (13 : Rat))) = N3.frac (266159825977464999631592570507782849219017603865830815718306028161244686326473825712779145580176485592745695524987875504668039354573957) (((3465 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((7436826177 : Int) * 17179869184 - (116200409 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge43 : (q11EdgeS005G014082F03AtanUp - q11EdgeS005G014082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((266159825977464999631592570507782849219017603865830815718306028161244686326473825712779145580176485592745695524987875504668039354573957 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 442 : Nat) : Int)) * (((3465 * 2 ^ 442 : Nat) : Int) : Int) = (266159826013254982941877123560413888942979348444040538006919066049077625008127201753932564537743370189208405868689493468210319612765317 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanH0) + ((q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G014082F03AtanUp - q11EdgeS005G014082F03AtanDown)) = N3.frac (266159826013254982941877123560413888942979348444040538006919066049077625008127201753932564537743370189208405868689493468210319612765317) (((3465 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G014082F03AtanSeries.lo = N3.frac (266159825977464999631592570132387040763074201556865078721112667462466658471124967944446509722893561647304384116039940158887586181094267) (((3465 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_6196d5ba79eb3032
  have hBridge52 : q11EdgeS005G014082F03AtanSeries.hi = N3.frac (266159826013254982941877123560413888942979348444040538006919066049077625008127201753932564537743370189208405868689493468210319612765317) (((3465 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_530eccd59ef6dd68
  have hInt53 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (266159825977464999631592570132387040763074201556865078721112667462466658471124967944446509722893561647304384116039940158887586181094267 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) = (266159825977464999631592570132387040763074201556865078721112667462466658471124967944446509722893561647304384116039940158887586181094267 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanH0) - ((q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanP6) / (13 : Rat))) = q11EdgeS005G014082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (266159826013254982941877123560413888942979348444040538006919066049077625008127201753932564537743370189208405868689493468210319612765317 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) = (266159826013254982941877123560413888942979348444040538006919066049077625008127201753932564537743370189208405868689493468210319612765317 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanH0) + ((q11EdgeS005G014082F03AtanDown * q11EdgeS005G014082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G014082F03AtanUp - q11EdgeS005G014082F03AtanDown)) = q11EdgeS005G014082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3ab5253cfc1a3684 : q11EdgeS005G014082F03AtanShifted.lo = N3.frac (944751584606955653011844948483747012922040422469587196606875101002794124020846014192904718339038477989766356198359467782178756122741286692193979798667) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4da3ea2c4b174404 : q11EdgeS005G014082F03AtanShifted.hi = N3.frac (944751584610368851806113323789224205972157830789065083786372498156031907953708996412554476938403586234382687915159133652148987200350306885233448905589) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanShifted_exact : atanS q11EdgeS005G014082F03AtanReduced = q11EdgeS005G014082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082F03AtanReduced q11EdgeS005G014082F03AtanRatio q11EdgeS005G014082F03AtanIndex q11EdgeS005G014082F03AtanSeries q11EdgeS005G014082F03AtanShifted
    q11EdgeS005G014082F03AtanIndex_exact q11EdgeS005G014082F03AtanRatio_exact q11EdgeS005G014082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082F03AtanSeries.lo = N3.frac (266159825977464999631592570132387040763074201556865078721112667462466658471124967944446509722893561647304384116039940158887586181094267) (((3465 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_6196d5ba79eb3032
  have hBridge9 : q11EdgeS005G014082F03AtanSeries.hi = N3.frac (266159826013254982941877123560413888942979348444040538006919066049077625008127201753932564537743370189208405868689493468210319612765317) (((3465 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_530eccd59ef6dd68
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) + (266159825977464999631592570132387040763074201556865078721112667462466658471124967944446509722893561647304384116039940158887586181094267 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) = (944751584606955653011844948483747012922040422469587196606875101002794124020846014192904718339038477989766356198359467782178756122741286692193979798667 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G014082F03AtanSeries.lo) = N3.frac (944751584606955653011844948483747012922040422469587196606875101002794124020846014192904718339038477989766356198359467782178756122741286692193979798667) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) + (266159826013254982941877123560413888942979348444040538006919066049077625008127201753932564537743370189208405868689493468210319612765317 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) = (944751584610368851806113323789224205972157830789065083786372498156031907953708996412554476938403586234382687915159133652148987200350306885233448905589 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G014082F03AtanSeries.hi) = N3.frac (944751584610368851806113323789224205972157830789065083786372498156031907953708996412554476938403586234382687915159133652148987200350306885233448905589) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082F03AtanShifted.lo = N3.frac (944751584606955653011844948483747012922040422469587196606875101002794124020846014192904718339038477989766356198359467782178756122741286692193979798667) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_3ab5253cfc1a3684
  have hBridge21 : q11EdgeS005G014082F03AtanShifted.hi = N3.frac (944751584610368851806113323789224205972157830789065083786372498156031907953708996412554476938403586234382687915159133652148987200350306885233448905589) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4da3ea2c4b174404
  have hInt22 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (944751584606955653011844948483747012922040422469587196606875101002794124020846014192904718339038477989766356198359467782178756122741286692193979798667 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) = (944751584606955653011844948483747012922040422469587196606875101002794124020846014192904718339038477989766356198359467782178756122741286692193979798667 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G014082F03AtanSeries.lo) = q11EdgeS005G014082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (944751584610368851806113323789224205972157830789065083786372498156031907953708996412554476938403586234382687915159133652148987200350306885233448905589 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) = (944751584610368851806113323789224205972157830789065083786372498156031907953708996412554476938403586234382687915159133652148987200350306885233448905589 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G014082F03AtanSeries.hi) = q11EdgeS005G014082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_441153fe253e0e43 : q11EdgeS005G014082F03AtanPositive.lo = N3.frac (4950214165510276352337469379234293893062631771133749975566764799403378230201597417067245475832227398032344867823628585062222949190113163120767525655691) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6f5c643e2f7f1c4 : q11EdgeS005G014082F03AtanPositive.hi = N3.frac (4950214165513689551150502013309553553863607002008024317887682615435868366542596555042421919649456749995386026331738492412871814146591838345813626514293) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G014082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F03AtanPositive_exact : atanP q11EdgeS005G014082F03AtanMagnitude = q11EdgeS005G014082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082F03AtanMagnitude q11EdgeS005G014082F03AtanReduced q11EdgeS005G014082F03AtanShifted q11EdgeS005G014082F03AtanPositive
    q11EdgeS005G014082F03AtanReduced_exact q11EdgeS005G014082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F03AtanMagnitude = N3.frac (962363436445522576749) (247518587368750000000) := by simp only [q11EdgeS005G014082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 247518587368750000000 < (962363436445522576749 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G014082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G014082F03AtanShifted.lo = N3.frac (944751584606955653011844948483747012922040422469587196606875101002794124020846014192904718339038477989766356198359467782178756122741286692193979798667) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_3ab5253cfc1a3684
  have hBridge24 : q11EdgeS005G014082F03AtanShifted.hi = N3.frac (944751584610368851806113323789224205972157830789065083786372498156031907953708996412554476938403586234382687915159133652148987200350306885233448905589) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4da3ea2c4b174404
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) - (944751584610368851806113323789224205972157830789065083786372498156031907953708996412554476938403586234382687915159133652148987200350306885233448905589 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) = (4950214165510276352337469379234293893062631771133749975566764799403378230201597417067245475832227398032344867823628585062222949190113163120767525655691 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082F03AtanShifted.hi) = N3.frac (4950214165510276352337469379234293893062631771133749975566764799403378230201597417067245475832227398032344867823628585062222949190113163120767525655691) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) - (944751584606955653011844948483747012922040422469587196606875101002794124020846014192904718339038477989766356198359467782178756122741286692193979798667 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) = (4950214165513689551150502013309553553863607002008024317887682615435868366542596555042421919649456749995386026331738492412871814146591838345813626514293 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082F03AtanShifted.lo) = N3.frac (4950214165513689551150502013309553553863607002008024317887682615435868366542596555042421919649456749995386026331738492412871814146591838345813626514293) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G014082F03AtanPositive.lo = N3.frac (4950214165510276352337469379234293893062631771133749975566764799403378230201597417067245475832227398032344867823628585062222949190113163120767525655691) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_441153fe253e0e43
  have hBridge46 : q11EdgeS005G014082F03AtanPositive.hi = N3.frac (4950214165513689551150502013309553553863607002008024317887682615435868366542596555042421919649456749995386026331738492412871814146591838345813626514293) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e6f5c643e2f7f1c4
  have hInt47 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (4950214165510276352337469379234293893062631771133749975566764799403378230201597417067245475832227398032344867823628585062222949190113163120767525655691 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) = (4950214165510276352337469379234293893062631771133749975566764799403378230201597417067245475832227398032344867823628585062222949190113163120767525655691 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082F03AtanShifted.hi) = q11EdgeS005G014082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (4950214165513689551150502013309553553863607002008024317887682615435868366542596555042421919649456749995386026331738492412871814146591838345813626514293 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) = (4950214165513689551150502013309553553863607002008024317887682615435868366542596555042421919649456749995386026331738492412871814146591838345813626514293 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082F03AtanShifted.lo) = q11EdgeS005G014082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G014082F03AtanValue_exact : atanI q11EdgeS005G014082F03AtanArgument = q11EdgeS005G014082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082F03AtanArgument q11EdgeS005G014082F03AtanMagnitude q11EdgeS005G014082F03AtanPositive q11EdgeS005G014082F03AtanValue
    q11EdgeS005G014082F03AtanMagnitude_exact q11EdgeS005G014082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F03AtanArgument = N3.frac (962363436445522576749) (247518587368750000000) := by simp only [q11EdgeS005G014082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 247518587368750000000 ≤ (962363436445522576749 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G014082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082F03AtanPositive.lo = N3.frac (4950214165510276352337469379234293893062631771133749975566764799403378230201597417067245475832227398032344867823628585062222949190113163120767525655691) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_441153fe253e0e43
  have hBridge10 : q11EdgeS005G014082F03AtanPositive.hi = N3.frac (4950214165513689551150502013309553553863607002008024317887682615435868366542596555042421919649456749995386026331738492412871814146591838345813626514293) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e6f5c643e2f7f1c4
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1450315224741 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) ≤ (4950214165510276352337469379234293893062631771133749975566764799403378230201597417067245475832227398032344867823628585062222949190113163120767525655691 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 949450660781116818950805655414383631916359674629534457253486608451785371984199114241858909245864473017370278640497681003524005583314204168653128073216 rfl
  have hInt13 : (4950214165510276352337469379234293893062631771133749975566764799403378230201597417067245475832227398032344867823628585062222949190113163120767525655691 : Int) * 1099511627776 < ((1450315224741 : Int)+1) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2803401093175376731220758855544907396367724101220936024373744542653551671588649629443106449016183823118356497133433325397802344752685795831346871926783 rfl
  have hBridge14 : (rdn q11EdgeS005G014082F03AtanPositive.lo) = N3.frac (1450315224741) 1099511627776 := root129_rdn_cert (1450315224741 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1450315224743 : Int)-1) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) < (4950214165513689551150502013309553553863607002008024317887682615435868366542596555042421919649456749995386026331738492412871814146591838345813626514293 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 949450689665245843876955281604988670463069626843257655828395368302583129710418792849749362192821359418399431091047792706869248969795683852009359802367 rfl
  have hInt17 : (4950214165513689551150502013309553553863607002008024317887682615435868366542596555042421919649456749995386026331738492412871814146591838345813626514293 : Int) * 1099511627776 ≤ (1450315224743 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2803401064291247706294609229354302357821014149007212825798835782802753913862429950835215996069226936717327344682883213694457101366204316147990640197632 rfl
  have hBridge18 : (rup q11EdgeS005G014082F03AtanPositive.hi) = N3.frac (1450315224743) 1099511627776 := root129_rup_cert (1450315224743 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G014082F03AtanValue.lo = N3.frac (1450315224741) (1099511627776) := by simp only [q11EdgeS005G014082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G014082F03AtanValue.hi = N3.frac (1450315224743) (1099511627776) := by simp only [q11EdgeS005G014082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1450315224741 : Int) * 1099511627776 = (1450315224741 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G014082F03AtanPositive.lo) = q11EdgeS005G014082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1450315224743 : Int) * 1099511627776 = (1450315224743 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G014082F03AtanPositive.hi) = q11EdgeS005G014082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G014082F03 : EV := ⟨⟨((1888870552807 : Rat) / 549755813888), ((3777741105621 : Rat) / 1099511627776)⟩, ⟨((3240367669701 : Rat) / 2199023255552), ((3240367669703 : Rat) / 2199023255552)⟩, ⟨((1450315224741 : Rat) / 1099511627776), ((1450315224743 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G014082F03AtU_exact : edge q11EdgeS005G014082F03U q11EdgeS005G014082Y = q11EdgeS005G014082F03 := by
  refine q11Edge082_exact q11EdgeS005G014082F03U q11EdgeS005G014082Y q11EdgeS005G014082F03LogArgument q11EdgeS005G014082F03AtanArgument q11EdgeS005G014082F03LogValue q11EdgeS005G014082F03AtanValue q11EdgeS005G014082F03
    q11EdgeS005G014082F03LogArgument_exact q11EdgeS005G014082F03AtanArgument_exact q11EdgeS005G014082F03LogValue_exact q11EdgeS005G014082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F03U = N3.frac (962363436445522576749) (227664057987200005000) := by simp only [q11EdgeS005G014082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 227664057987200005000 ≤ (962363436445522576749 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G014082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082F03LogValue.lo = N3.frac (3240367669701) (1099511627776) := by simp only [q11EdgeS005G014082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082F03LogValue.hi = N3.frac (3240367669703) (1099511627776) := by simp only [q11EdgeS005G014082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3240367669701 : Int) * (2199023255552 : Int) = (3240367669701 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.lo) = N3.frac (3240367669701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3240367669703 : Int) * (2199023255552 : Int) = (3240367669703 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.hi) = N3.frac (3240367669703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082F03AtanValue.lo = N3.frac (1450315224741) (1099511627776) := by simp only [q11EdgeS005G014082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082F03AtanValue.hi = N3.frac (1450315224743) (1099511627776) := by simp only [q11EdgeS005G014082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3240367669701 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1041344414149 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.lo) - (1 : Rat)) = N3.frac (1041344414149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (962363436445522576749 : Int) * (1041344414149 : Int) * (500638557967191863340050677760000 : Int) = (1002151788923781102638840294021601 : Int) * 227664057987200005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.lo) - (1 : Rat))) = N3.frac (1002151788923781102638840294021601) (500638557967191863340050677760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (1450315224741 : Int) * (3128990987294949145875316736 : Int) = (4487249695841043751128046875 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082F03AtanValue.lo) = N3.frac (4487249695841043751128046875) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1002151788923781102638840294021601 : Int) * 3128990987294949145875316736 + (4487249695841043751128046875 : Int) * 500638557967191863340050677760000) * (500638557967191863340050677760000 : Int) = (1720111740258348102819327794021601 : Int) * 500638557967191863340050677760000 * 3128990987294949145875316736 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F03AtanValue.lo)) = N3.frac (1720111740258348102819327794021601) (500638557967191863340050677760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3240367669703 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1041344414151 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.hi) - (1 : Rat)) = N3.frac (1041344414151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (962363436445522576749 : Int) * (1041344414151 : Int) * (500638557967191863340050677760000 : Int) = (1002151788925705829511731339175099 : Int) * 227664057987200005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.hi) - (1 : Rat))) = N3.frac (1002151788925705829511731339175099) (500638557967191863340050677760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (184058293370291126227959808 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (1450315224743 : Int) * (184058293370291126227959808 : Int) = (263955864461601865636015625 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082F03AtanValue.hi) = N3.frac (263955864461601865636015625) (184058293370291126227959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (184058293370291126227959808 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1002151788925705829511731339175099 : Int) * 184058293370291126227959808 + (263955864461601865636015625 : Int) * 500638557967191863340050677760000) * (500638557967191863340050677760000 : Int) = (1720111740261262904041693839175099 : Int) * 500638557967191863340050677760000 * 184058293370291126227959808 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F03AtanValue.hi)) = N3.frac (1720111740261262904041693839175099) (500638557967191863340050677760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (500638557967191863340050677760000 : Nat) := by decide +kernel
  have hInt79 : (3777741105614 : Int) * 500638557967191863340050677760000 ≤ (1720111740258348102819327794021601 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1720111740258348102819327794021601 : Int) * 1099511627776 < ((3777741105614 : Int)+1) * 500638557967191863340050677760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F03AtanValue.lo))) = N3.frac (3777741105614) 1099511627776 := root129_rdn_cert (3777741105614 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (500638557967191863340050677760000 : Nat) := by decide +kernel
  have hInt83 : ((3777741105621 : Int)-1) * 500638557967191863340050677760000 < (1720111740261262904041693839175099 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1720111740261262904041693839175099 : Int) * 1099511627776 ≤ (3777741105621 : Int) * 500638557967191863340050677760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F03AtanValue.hi))) = N3.frac (3777741105621) 1099511627776 := root129_rup_cert (3777741105621 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082F03.g.lo = N3.frac (1888870552807) (549755813888) := by simp only [q11EdgeS005G014082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3777741105614 : Int) * 549755813888 = (1888870552807 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F03AtanValue.lo))) = q11EdgeS005G014082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082F03.g.hi = N3.frac (3777741105621) (1099511627776) := by simp only [q11EdgeS005G014082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3777741105621 : Int) * 1099511627776 = (3777741105621 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F03AtanValue.hi))) = q11EdgeS005G014082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082F03.l.lo = N3.frac (3240367669701) (2199023255552) := by simp only [q11EdgeS005G014082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3240367669701 : Int) * 2199023255552 = (3240367669701 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.lo) = q11EdgeS005G014082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082F03.l.hi = N3.frac (3240367669703) (2199023255552) := by simp only [q11EdgeS005G014082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3240367669703 : Int) * 2199023255552 = (3240367669703 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F03LogValue.hi) = q11EdgeS005G014082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082F03.a.lo = N3.frac (1450315224741) (1099511627776) := by simp only [q11EdgeS005G014082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1450315224741 : Int) * 1099511627776 = (1450315224741 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082F03AtanValue.lo = q11EdgeS005G014082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082F03.a.hi = N3.frac (1450315224743) (1099511627776) := by simp only [q11EdgeS005G014082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1450315224743 : Int) * 1099511627776 = (1450315224743 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082F03AtanValue.hi = q11EdgeS005G014082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082F03_exact : edge (q11EdgeS005G014082X + frequencyEdge 3) q11EdgeS005G014082Y = q11EdgeS005G014082F03 := by
  rw [q11EdgeS005G014082F03U_exact]
  exact q11EdgeS005G014082F03AtU_exact

end Li2Lean.P0.Q11Data
end
