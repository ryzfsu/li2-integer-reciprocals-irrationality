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

def q11EdgeS005G014082F04U : Rat := ((1190027494432722581749 : Rat) / 227664057987200005000)
def q11EdgeS005G014082F04LogArgument : Rat := ((1477430888598845102347670609267519987899001 : Rat) / 51830923299199166392004419872000025000000)
def q11EdgeS005G014082F04AtanArgument : Rat := ((1190027494432722581749 : Rat) / 247518587368750000000)
theorem q11EdgeS005G014082F04U_exact : q11EdgeS005G014082X + frequencyEdge 4 = q11EdgeS005G014082F04U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 2 + (9 : Int) * 227664057987200005000) * (227664057987200005000 : Int) = (1190027494432722581749 : Int) * 227664057987200005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X + frequencyEdge 4) = N3.frac (1190027494432722581749) (227664057987200005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082F04U = N3.frac (1190027494432722581749) (227664057987200005000) := by simp only [q11EdgeS005G014082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1190027494432722581749 : Int) * 227664057987200005000 = (1190027494432722581749 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X + frequencyEdge 4) = q11EdgeS005G014082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082F04LogArgument_exact : q11EdgeS005G014082F04U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082F04LogArgument := by
  have hBridge1 : q11EdgeS005G014082F04U = N3.frac (1190027494432722581749) (227664057987200005000) := by simp only [q11EdgeS005G014082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1190027494432722581749 : Int) * (1190027494432722581749 : Int) * (51830923299199166392004419872000025000000 : Int) = (1416165437505823575299194046767519987899001 : Int) * 227664057987200005000 * 227664057987200005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F04U * q11EdgeS005G014082F04U) = N3.frac (1416165437505823575299194046767519987899001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04U ^ 2) = (q11EdgeS005G014082F04U * q11EdgeS005G014082F04U) := pow_two q11EdgeS005G014082F04U
  have hBridge8 : (q11EdgeS005G014082F04U ^ 2) = N3.frac (1416165437505823575299194046767519987899001) (51830923299199166392004419872000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1416165437505823575299194046767519987899001 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 51830923299199166392004419872000025000000) * (51830923299199166392004419872000025000000 : Int) = (1477430888598845102347670609267519987899001 : Int) * 51830923299199166392004419872000025000000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082F04U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (1477430888598845102347670609267519987899001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082F04LogArgument = N3.frac (1477430888598845102347670609267519987899001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1477430888598845102347670609267519987899001 : Int) * 51830923299199166392004419872000025000000 = (1477430888598845102347670609267519987899001 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082F04U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082F04AtanArgument_exact : q11EdgeS005G014082F04U / q11EdgeS005G014082Y = q11EdgeS005G014082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G014082F04U = N3.frac (1190027494432722581749) (227664057987200005000) := by simp only [q11EdgeS005G014082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1190027494432722581749 : Int) * 45532811597440001 * (247518587368750000000 : Int) = (1190027494432722581749 : Int) * 227664057987200005000 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F04U / q11EdgeS005G014082Y) = N3.frac (1190027494432722581749) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082F04AtanArgument = N3.frac (1190027494432722581749) (247518587368750000000) := by simp only [q11EdgeS005G014082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1190027494432722581749 : Int) * 247518587368750000000 = (1190027494432722581749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082F04U / q11EdgeS005G014082Y) = q11EdgeS005G014082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082F04LogK : Int := 5
def q11EdgeS005G014082F04LogDown : Rat := ((979417991379 : Rat) / 1099511627776)
def q11EdgeS005G014082F04LogUp : Rat := ((244854497845 : Rat) / 274877906944)
def q11EdgeS005G014082F04LogY : Rat := ((-120093636397 : Rat) / 2078929619155)
theorem q11EdgeS005G014082F04LogK_exact : logRed q11EdgeS005G014082F04LogArgument = q11EdgeS005G014082F04LogK := by
  have hBridge1 : q11EdgeS005G014082F04LogArgument = N3.frac (1477430888598845102347670609267519987899001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830923299199166392004419872000025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-6916436983152691889521520783156561898999 : Int) * 1477430888598845102347670609267519987899001 + (197151757821668648231903366468247597123871 : Int) * 51830923299199166392004419872000025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082F04LogArgument.num = (1477430888598845102347670609267519987899001 : Int) ∧ q11EdgeS005G014082F04LogArgument.den = (51830923299199166392004419872000025000000 : Nat) := N3.canonical hInt2 (-6916436983152691889521520783156561898999) (197151757821668648231903366468247597123871) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1477430888598845102347670609267519987899001 := by decide +kernel
  have hInt6 : (1477430888598845102347670609267519987899001 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1477430888598845102347670609267519987899001 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 51830923299199166392004419872000025000000 := by decide +kernel
  have hInt9 : (51830923299199166392004419872000025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 51830923299199166392004419872000025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1658589545574373324544141435904000800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1477430888598845102347670609267519987899001 : Int) * 1 * (1658589545574373324544141435904000800000000 : Int) = (1477430888598845102347670609267519987899001 : Int) * 51830923299199166392004419872000025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F04LogArgument / pow2z (5 : Int)) = N3.frac (1477430888598845102347670609267519987899001) (1658589545574373324544141435904000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1658589545574373324544141435904000800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1477430888598845102347670609267519987899001 : Int) * 3 ≤ (4 : Int) * 1658589545574373324544141435904000800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G014082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1658589545574373324544141435904000800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1658589545574373324544141435904000800000000 ≤ (1477430888598845102347670609267519987899001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G014082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 135 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1477430888598845102347670609267519987899001 : Int) - (Nat.log2 51830923299199166392004419872000025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G014082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G014082F04LogDown_exact : rdn (q11EdgeS005G014082F04LogArgument / pow2z q11EdgeS005G014082F04LogK) = q11EdgeS005G014082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G014082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G014082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F04LogArgument = N3.frac (1477430888598845102347670609267519987899001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1658589545574373324544141435904000800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1477430888598845102347670609267519987899001 : Int) * 1 * (1658589545574373324544141435904000800000000 : Int) = (1477430888598845102347670609267519987899001 : Int) * 51830923299199166392004419872000025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F04LogArgument / pow2z q11EdgeS005G014082F04LogK) = N3.frac (1477430888598845102347670609267519987899001) (1658589545574373324544141435904000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1658589545574373324544141435904000800000000 : Nat) := by decide +kernel
  have hInt17 : (979417991379 : Int) * 1658589545574373324544141435904000800000000 ≤ (1477430888598845102347670609267519987899001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1477430888598845102347670609267519987899001 : Int) * 1099511627776 < ((979417991379 : Int)+1) * 1658589545574373324544141435904000800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082F04LogArgument / pow2z q11EdgeS005G014082F04LogK)) = N3.frac (979417991379) 1099511627776 := root129_rdn_cert (979417991379 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082F04LogDown = N3.frac (979417991379) (1099511627776) := by simp only [q11EdgeS005G014082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (979417991379 : Int) * 1099511627776 = (979417991379 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082F04LogArgument / pow2z q11EdgeS005G014082F04LogK)) = q11EdgeS005G014082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082F04LogUp_exact : rup (q11EdgeS005G014082F04LogArgument / pow2z q11EdgeS005G014082F04LogK) = q11EdgeS005G014082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G014082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G014082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F04LogArgument = N3.frac (1477430888598845102347670609267519987899001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1658589545574373324544141435904000800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1477430888598845102347670609267519987899001 : Int) * 1 * (1658589545574373324544141435904000800000000 : Int) = (1477430888598845102347670609267519987899001 : Int) * 51830923299199166392004419872000025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F04LogArgument / pow2z q11EdgeS005G014082F04LogK) = N3.frac (1477430888598845102347670609267519987899001) (1658589545574373324544141435904000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1658589545574373324544141435904000800000000 : Nat) := by decide +kernel
  have hInt17 : ((979417991380 : Int)-1) * 1658589545574373324544141435904000800000000 < (1477430888598845102347670609267519987899001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1477430888598845102347670609267519987899001 : Int) * 1099511627776 ≤ (979417991380 : Int) * 1658589545574373324544141435904000800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082F04LogArgument / pow2z q11EdgeS005G014082F04LogK)) = N3.frac (979417991380) 1099511627776 := root129_rup_cert (979417991380 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082F04LogUp = N3.frac (244854497845) (274877906944) := by simp only [q11EdgeS005G014082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (979417991380 : Int) * 274877906944 = (244854497845 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082F04LogArgument / pow2z q11EdgeS005G014082F04LogK)) = q11EdgeS005G014082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082F04LogY_exact : logCoordinate q11EdgeS005G014082F04LogDown = q11EdgeS005G014082F04LogY := by
  have hBridge1 : q11EdgeS005G014082F04LogDown = N3.frac (979417991379) (1099511627776) := by simp only [q11EdgeS005G014082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((979417991379 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-120093636397 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082F04LogDown - (1 : Rat)) = N3.frac (-120093636397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((979417991379 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2078929619155 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082F04LogDown + (1 : Rat)) = N3.frac (2078929619155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-120093636397 : Int) * 1099511627776 * (2078929619155 : Int) = (-120093636397 : Int) * 1099511627776 * (2078929619155 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082F04LogDown - (1 : Rat)) / (q11EdgeS005G014082F04LogDown + (1 : Rat))) = N3.frac (-120093636397) (2078929619155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082F04LogDown = ((q11EdgeS005G014082F04LogDown - (1 : Rat)) / (q11EdgeS005G014082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082F04LogDown = N3.frac (-120093636397) (2078929619155) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-120093636397 : Int) * 2078929619155 = (-120093636397 : Int) * 2078929619155 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082F04LogDown = q11EdgeS005G014082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082F04LogH0 : Rat := ((149457202044264934931361450642611252959324259122875450633504634368506440820045496832920306201232118847375363794716868344491716 : Rat) / 149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875)
def q11EdgeS005G014082F04LogH1 : Rat := ((11537268286453955439300320195619332315798876313532875916737056487949962140567223905280182219756734049 : Rat) / 34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875)
def q11EdgeS005G014082F04LogH2 : Rat := ((1602287885265559271267369685900690069813659290212818327946991594952012949536 : Rat) / 7992339349933725251463984419197428212504988778357848986584998820349712796875)
def q11EdgeS005G014082F04LogH3 : Rat := ((1854057288687504478997765647301901411274853348020703 : Rat) / 12944711683555165005672719594171068494473229398533125)
def q11EdgeS005G014082F04LogH4 : Rat := ((47671234308926980360328756 : Rat) / 427872887778595380948488475)
def q11EdgeS005G014082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082F04LogP1 : Rat := ((14422481503054843141609 : Rat) / 4321948361399953342914025)
def q11EdgeS005G014082F04LogP2 : Rat := ((208007972705959087399847432086835544827108881 : Rat) / 18679237638607741710927445301834153671678541700625)
def q11EdgeS005G014082F04LogP3 : Rat := ((2999991138839631606601973875442864575394838501359175942782744529529 : Rat) / 80730700504381063146100852719165941540454432104624737238232311316663765625)
def q11EdgeS005G014082F04LogP4 : Rat := ((43267316709243020668404267998006204504515838757021944179124445949908019941841629029072161 : Rat) / 348913918759580122726246254325614605883983885708085691662304424051029202368716272328237067125390625)
def q11EdgeS005G014082F04LogP5 : Rat := ((624022074925873210299233718589211534447489605646981277113455605475407897413430502485376307679830632703602647049 : Rat) / 1507987939452603752662005459760336768425313861423754389033651250947447855682842720083258202344555419983410823803503916015625)
def q11EdgeS005G014082F04LogP6 : Rat := ((8999946833116309802686229074077230923015941946111711670973183662624840838355745596956217039373079665634234564148539781143575552961841 : Rat) / 6517446003928072843458105081621315574184104544225602579185848346146946030716822150782947235411037608171686311251774547170333739888159209804931640625)
theorem q11EdgeS005G014082F04LogH6_exact : hsum (q11EdgeS005G014082F04LogY ^ 2) 6 0 = q11EdgeS005G014082F04LogH6 := by
  have hBridge1 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge8 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082F04LogH5_exact : hsum (q11EdgeS005G014082F04LogY ^ 2) 5 1 = q11EdgeS005G014082F04LogH5 := by
  have hBridge1 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge8 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14422481503054843141609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4321948361399953342914025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH6)) = q11EdgeS005G014082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F04LogY ^ 2) 5 0 q11EdgeS005G014082F04LogH6 q11EdgeS005G014082F04LogH5 q11EdgeS005G014082F04LogH6_exact hBridge32
theorem q11EdgeS005G014082F04LogH4_exact : hsum (q11EdgeS005G014082F04LogY ^ 2) 4 2 = q11EdgeS005G014082F04LogH4 := by
  have hBridge1 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge8 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F04LogH4 = N3.frac (47671234308926980360328756) (427872887778595380948488475) := by simp only [q11EdgeS005G014082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47541431975399486772054275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14422481503054843141609 : Int) * (1 : Int) * (47541431975399486772054275 : Int) = (14422481503054843141609 : Int) * 4321948361399953342914025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH5) = N3.frac (14422481503054843141609) (47541431975399486772054275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47541431975399486772054275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (427872887778595380948488475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47541431975399486772054275 + (14422481503054843141609 : Int) * 9) * (427872887778595380948488475 : Int) = (47671234308926980360328756 : Int) * 9 * 47541431975399486772054275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH5)) = N3.frac (47671234308926980360328756) (427872887778595380948488475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (427872887778595380948488475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (427872887778595380948488475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47671234308926980360328756 : Int) * 427872887778595380948488475 = (47671234308926980360328756 : Int) * 427872887778595380948488475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH5)) = q11EdgeS005G014082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F04LogY ^ 2) 4 1 q11EdgeS005G014082F04LogH5 q11EdgeS005G014082F04LogH4 q11EdgeS005G014082F04LogH5_exact hBridge32
theorem q11EdgeS005G014082F04LogH3_exact : hsum (q11EdgeS005G014082F04LogY ^ 2) 3 3 = q11EdgeS005G014082F04LogH3 := by
  have hBridge1 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge8 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F04LogH3 = N3.frac (1854057288687504478997765647301901411274853348020703) (12944711683555165005672719594171068494473229398533125) := by simp only [q11EdgeS005G014082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F04LogH4 = N3.frac (47671234308926980360328756) (427872887778595380948488475) := by simp only [q11EdgeS005G014082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (427872887778595380948488475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1849244526222166429381817084881581213496175628361875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14422481503054843141609 : Int) * (47671234308926980360328756 : Int) * (1849244526222166429381817084881581213496175628361875 : Int) = (687537495048292802278366060045742539811102808404 : Int) * 4321948361399953342914025 * 427872887778595380948488475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH4) = N3.frac (687537495048292802278366060045742539811102808404) (1849244526222166429381817084881581213496175628361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1849244526222166429381817084881581213496175628361875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12944711683555165005672719594171068494473229398533125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1849244526222166429381817084881581213496175628361875 + (687537495048292802278366060045742539811102808404 : Int) * 7) * (12944711683555165005672719594171068494473229398533125 : Int) = (1854057288687504478997765647301901411274853348020703 : Int) * 7 * 1849244526222166429381817084881581213496175628361875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH4)) = N3.frac (1854057288687504478997765647301901411274853348020703) (12944711683555165005672719594171068494473229398533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12944711683555165005672719594171068494473229398533125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12944711683555165005672719594171068494473229398533125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1854057288687504478997765647301901411274853348020703 : Int) * 12944711683555165005672719594171068494473229398533125 = (1854057288687504478997765647301901411274853348020703 : Int) * 12944711683555165005672719594171068494473229398533125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH4)) = q11EdgeS005G014082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F04LogY ^ 2) 3 2 q11EdgeS005G014082F04LogH4 q11EdgeS005G014082F04LogH3 q11EdgeS005G014082F04LogH4_exact hBridge32
theorem q11EdgeS005G014082F04LogH2_exact : hsum (q11EdgeS005G014082F04LogY ^ 2) 2 4 = q11EdgeS005G014082F04LogH2 := by
  have hBridge1 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge8 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F04LogH2 = N3.frac (1602287885265559271267369685900690069813659290212818327946991594952012949536) (7992339349933725251463984419197428212504988778357848986584998820349712796875) := by simp only [q11EdgeS005G014082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F04LogH3 = N3.frac (1854057288687504478997765647301901411274853348020703) (12944711683555165005672719594171068494473229398533125) := by simp only [q11EdgeS005G014082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12944711683555165005672719594171068494473229398533125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7992339349933725251463984419197428212504988778357848986584998820349712796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14422481503054843141609 : Int) * (1854057288687504478997765647301901411274853348020703 : Int) * (7992339349933725251463984419197428212504988778357848986584998820349712796875 : Int) = (3820015278814220974572802061204427312661534541248530629991830882070390161 : Int) * 4321948361399953342914025 * 12944711683555165005672719594171068494473229398533125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH3) = N3.frac (3820015278814220974572802061204427312661534541248530629991830882070390161) (7992339349933725251463984419197428212504988778357848986584998820349712796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7992339349933725251463984419197428212504988778357848986584998820349712796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7992339349933725251463984419197428212504988778357848986584998820349712796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7992339349933725251463984419197428212504988778357848986584998820349712796875 + (3820015278814220974572802061204427312661534541248530629991830882070390161 : Int) * 5) * (7992339349933725251463984419197428212504988778357848986584998820349712796875 : Int) = (1602287885265559271267369685900690069813659290212818327946991594952012949536 : Int) * 5 * 7992339349933725251463984419197428212504988778357848986584998820349712796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH3)) = N3.frac (1602287885265559271267369685900690069813659290212818327946991594952012949536) (7992339349933725251463984419197428212504988778357848986584998820349712796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7992339349933725251463984419197428212504988778357848986584998820349712796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7992339349933725251463984419197428212504988778357848986584998820349712796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1602287885265559271267369685900690069813659290212818327946991594952012949536 : Int) * 7992339349933725251463984419197428212504988778357848986584998820349712796875 = (1602287885265559271267369685900690069813659290212818327946991594952012949536 : Int) * 7992339349933725251463984419197428212504988778357848986584998820349712796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH3)) = q11EdgeS005G014082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F04LogY ^ 2) 2 3 q11EdgeS005G014082F04LogH3 q11EdgeS005G014082F04LogH2 q11EdgeS005G014082F04LogH3_exact hBridge32
theorem q11EdgeS005G014082F04LogH1_exact : hsum (q11EdgeS005G014082F04LogY ^ 2) 1 5 = q11EdgeS005G014082F04LogH1 := by
  have hBridge1 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge8 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F04LogH1 = N3.frac (11537268286453955439300320195619332315798876313532875916737056487949962140567223905280182219756734049) (34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875) := by simp only [q11EdgeS005G014082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F04LogH2 = N3.frac (1602287885265559271267369685900690069813659290212818327946991594952012949536) (7992339349933725251463984419197428212504988778357848986584998820349712796875) := by simp only [q11EdgeS005G014082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7992339349933725251463984419197428212504988778357848986584998820349712796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14422481503054843141609 : Int) * (1602287885265559271267369685900690069813659290212818327946991594952012949536 : Int) * (34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 : Int) = (23108967387811389334193802874050321627408085166048091881010494265998462399586918448359004618843424 : Int) * 4321948361399953342914025 * 7992339349933725251463984419197428212504988778357848986584998820349712796875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH2) = N3.frac (23108967387811389334193802874050321627408085166048091881010494265998462399586918448359004618843424) (34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 + (23108967387811389334193802874050321627408085166048091881010494265998462399586918448359004618843424 : Int) * 3) * (34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 : Int) = (11537268286453955439300320195619332315798876313532875916737056487949962140567223905280182219756734049 : Int) * 3 * 34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH2)) = N3.frac (11537268286453955439300320195619332315798876313532875916737056487949962140567223905280182219756734049) (34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11537268286453955439300320195619332315798876313532875916737056487949962140567223905280182219756734049 : Int) * 34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 = (11537268286453955439300320195619332315798876313532875916737056487949962140567223905280182219756734049 : Int) * 34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH2)) = q11EdgeS005G014082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F04LogY ^ 2) 1 4 q11EdgeS005G014082F04LogH2 q11EdgeS005G014082F04LogH1 q11EdgeS005G014082F04LogH2_exact hBridge32
theorem q11EdgeS005G014082F04LogH0_exact : hsum (q11EdgeS005G014082F04LogY ^ 2) 0 6 = q11EdgeS005G014082F04LogH0 := by
  have hBridge1 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge8 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F04LogH0 = N3.frac (149457202044264934931361450642611252959324259122875450633504634368506440820045496832920306201232118847375363794716868344491716) (149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875) := by simp only [q11EdgeS005G014082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F04LogH1 = N3.frac (11537268286453955439300320195619332315798876313532875916737056487949962140567223905280182219756734049) (34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875) := by simp only [q11EdgeS005G014082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14422481503054843141609 : Int) * (11537268286453955439300320195619332315798876313532875916737056487949962140567223905280182219756734049 : Int) * (149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 : Int) = (166396038457163417822910126337912885218186841923766119173160524709103107444067544677744169121132269017692238169980658944841 : Int) * 4321948361399953342914025 * 34542477957198432149898379178235845982514404685100483474568137981051891034502910960495469645413671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH1) = N3.frac (166396038457163417822910126337912885218186841923766119173160524709103107444067544677744169121132269017692238169980658944841) (149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 + (166396038457163417822910126337912885218186841923766119173160524709103107444067544677744169121132269017692238169980658944841 : Int) * 1) * (149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 : Int) = (149457202044264934931361450642611252959324259122875450633504634368506440820045496832920306201232118847375363794716868344491716 : Int) * 1 * 149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH1)) = N3.frac (149457202044264934931361450642611252959324259122875450633504634368506440820045496832920306201232118847375363794716868344491716) (149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (149457202044264934931361450642611252959324259122875450633504634368506440820045496832920306201232118847375363794716868344491716 : Int) * 149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 = (149457202044264934931361450642611252959324259122875450633504634368506440820045496832920306201232118847375363794716868344491716 : Int) * 149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082F04LogY ^ 2) * q11EdgeS005G014082F04LogH1)) = q11EdgeS005G014082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F04LogY ^ 2) 0 5 q11EdgeS005G014082F04LogH1 q11EdgeS005G014082F04LogH0 q11EdgeS005G014082F04LogH1_exact hBridge32
theorem q11EdgeS005G014082F04LogP0_exact : (q11EdgeS005G014082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082F04LogP0 := by
  have hBridge1 : q11EdgeS005G014082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082F04LogP1_exact : (q11EdgeS005G014082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082F04LogP1 := by
  have hBridge1 : q11EdgeS005G014082F04LogP1 = N3.frac (14422481503054843141609) (4321948361399953342914025) := by simp only [q11EdgeS005G014082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge10 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (14422481503054843141609 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 1 * 4321948361399953342914025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F04LogP0 * (q11EdgeS005G014082F04LogY ^ 2)) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14422481503054843141609 : Int) * 4321948361399953342914025 = (14422481503054843141609 : Int) * 4321948361399953342914025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F04LogP0 * (q11EdgeS005G014082F04LogY ^ 2)) = q11EdgeS005G014082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F04LogY ^ 2) 0 q11EdgeS005G014082F04LogP0 q11EdgeS005G014082F04LogP1 q11EdgeS005G014082F04LogP0_exact hBridge19
theorem q11EdgeS005G014082F04LogP2_exact : (q11EdgeS005G014082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082F04LogP2 := by
  have hBridge1 : q11EdgeS005G014082F04LogP2 = N3.frac (208007972705959087399847432086835544827108881) (18679237638607741710927445301834153671678541700625) := by simp only [q11EdgeS005G014082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F04LogP1 = N3.frac (14422481503054843141609) (4321948361399953342914025) := by simp only [q11EdgeS005G014082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge10 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge9.trans hBridge8
  have hInt11 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18679237638607741710927445301834153671678541700625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14422481503054843141609 : Int) * (14422481503054843141609 : Int) * (18679237638607741710927445301834153671678541700625 : Int) = (208007972705959087399847432086835544827108881 : Int) * 4321948361399953342914025 * 4321948361399953342914025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F04LogP1 * (q11EdgeS005G014082F04LogY ^ 2)) = N3.frac (208007972705959087399847432086835544827108881) (18679237638607741710927445301834153671678541700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18679237638607741710927445301834153671678541700625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18679237638607741710927445301834153671678541700625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (208007972705959087399847432086835544827108881 : Int) * 18679237638607741710927445301834153671678541700625 = (208007972705959087399847432086835544827108881 : Int) * 18679237638607741710927445301834153671678541700625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F04LogP1 * (q11EdgeS005G014082F04LogY ^ 2)) = q11EdgeS005G014082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F04LogY ^ 2) 1 q11EdgeS005G014082F04LogP1 q11EdgeS005G014082F04LogP2 q11EdgeS005G014082F04LogP1_exact hBridge19
theorem q11EdgeS005G014082F04LogP3_exact : (q11EdgeS005G014082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082F04LogP3 := by
  have hBridge1 : q11EdgeS005G014082F04LogP3 = N3.frac (2999991138839631606601973875442864575394838501359175942782744529529) (80730700504381063146100852719165941540454432104624737238232311316663765625) := by simp only [q11EdgeS005G014082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F04LogP2 = N3.frac (208007972705959087399847432086835544827108881) (18679237638607741710927445301834153671678541700625) := by simp only [q11EdgeS005G014082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge10 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge9.trans hBridge8
  have hInt11 : (18679237638607741710927445301834153671678541700625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (80730700504381063146100852719165941540454432104624737238232311316663765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (208007972705959087399847432086835544827108881 : Int) * (14422481503054843141609 : Int) * (80730700504381063146100852719165941540454432104624737238232311316663765625 : Int) = (2999991138839631606601973875442864575394838501359175942782744529529 : Int) * 18679237638607741710927445301834153671678541700625 * 4321948361399953342914025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F04LogP2 * (q11EdgeS005G014082F04LogY ^ 2)) = N3.frac (2999991138839631606601973875442864575394838501359175942782744529529) (80730700504381063146100852719165941540454432104624737238232311316663765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80730700504381063146100852719165941540454432104624737238232311316663765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (80730700504381063146100852719165941540454432104624737238232311316663765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2999991138839631606601973875442864575394838501359175942782744529529 : Int) * 80730700504381063146100852719165941540454432104624737238232311316663765625 = (2999991138839631606601973875442864575394838501359175942782744529529 : Int) * 80730700504381063146100852719165941540454432104624737238232311316663765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F04LogP2 * (q11EdgeS005G014082F04LogY ^ 2)) = q11EdgeS005G014082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F04LogY ^ 2) 2 q11EdgeS005G014082F04LogP2 q11EdgeS005G014082F04LogP3 q11EdgeS005G014082F04LogP2_exact hBridge19
theorem q11EdgeS005G014082F04LogP4_exact : (q11EdgeS005G014082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082F04LogP4 := by
  have hBridge1 : q11EdgeS005G014082F04LogP4 = N3.frac (43267316709243020668404267998006204504515838757021944179124445949908019941841629029072161) (348913918759580122726246254325614605883983885708085691662304424051029202368716272328237067125390625) := by simp only [q11EdgeS005G014082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F04LogP3 = N3.frac (2999991138839631606601973875442864575394838501359175942782744529529) (80730700504381063146100852719165941540454432104624737238232311316663765625) := by simp only [q11EdgeS005G014082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge10 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge9.trans hBridge8
  have hInt11 : (80730700504381063146100852719165941540454432104624737238232311316663765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (348913918759580122726246254325614605883983885708085691662304424051029202368716272328237067125390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2999991138839631606601973875442864575394838501359175942782744529529 : Int) * (14422481503054843141609 : Int) * (348913918759580122726246254325614605883983885708085691662304424051029202368716272328237067125390625 : Int) = (43267316709243020668404267998006204504515838757021944179124445949908019941841629029072161 : Int) * 80730700504381063146100852719165941540454432104624737238232311316663765625 * 4321948361399953342914025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F04LogP3 * (q11EdgeS005G014082F04LogY ^ 2)) = N3.frac (43267316709243020668404267998006204504515838757021944179124445949908019941841629029072161) (348913918759580122726246254325614605883983885708085691662304424051029202368716272328237067125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (348913918759580122726246254325614605883983885708085691662304424051029202368716272328237067125390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (348913918759580122726246254325614605883983885708085691662304424051029202368716272328237067125390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43267316709243020668404267998006204504515838757021944179124445949908019941841629029072161 : Int) * 348913918759580122726246254325614605883983885708085691662304424051029202368716272328237067125390625 = (43267316709243020668404267998006204504515838757021944179124445949908019941841629029072161 : Int) * 348913918759580122726246254325614605883983885708085691662304424051029202368716272328237067125390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F04LogP3 * (q11EdgeS005G014082F04LogY ^ 2)) = q11EdgeS005G014082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F04LogY ^ 2) 3 q11EdgeS005G014082F04LogP3 q11EdgeS005G014082F04LogP4 q11EdgeS005G014082F04LogP3_exact hBridge19
theorem q11EdgeS005G014082F04LogP5_exact : (q11EdgeS005G014082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082F04LogP5 := by
  have hBridge1 : q11EdgeS005G014082F04LogP5 = N3.frac (624022074925873210299233718589211534447489605646981277113455605475407897413430502485376307679830632703602647049) (1507987939452603752662005459760336768425313861423754389033651250947447855682842720083258202344555419983410823803503916015625) := by simp only [q11EdgeS005G014082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F04LogP4 = N3.frac (43267316709243020668404267998006204504515838757021944179124445949908019941841629029072161) (348913918759580122726246254325614605883983885708085691662304424051029202368716272328237067125390625) := by simp only [q11EdgeS005G014082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge10 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge9.trans hBridge8
  have hInt11 : (348913918759580122726246254325614605883983885708085691662304424051029202368716272328237067125390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1507987939452603752662005459760336768425313861423754389033651250947447855682842720083258202344555419983410823803503916015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43267316709243020668404267998006204504515838757021944179124445949908019941841629029072161 : Int) * (14422481503054843141609 : Int) * (1507987939452603752662005459760336768425313861423754389033651250947447855682842720083258202344555419983410823803503916015625 : Int) = (624022074925873210299233718589211534447489605646981277113455605475407897413430502485376307679830632703602647049 : Int) * 348913918759580122726246254325614605883983885708085691662304424051029202368716272328237067125390625 * 4321948361399953342914025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F04LogP4 * (q11EdgeS005G014082F04LogY ^ 2)) = N3.frac (624022074925873210299233718589211534447489605646981277113455605475407897413430502485376307679830632703602647049) (1507987939452603752662005459760336768425313861423754389033651250947447855682842720083258202344555419983410823803503916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1507987939452603752662005459760336768425313861423754389033651250947447855682842720083258202344555419983410823803503916015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1507987939452603752662005459760336768425313861423754389033651250947447855682842720083258202344555419983410823803503916015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (624022074925873210299233718589211534447489605646981277113455605475407897413430502485376307679830632703602647049 : Int) * 1507987939452603752662005459760336768425313861423754389033651250947447855682842720083258202344555419983410823803503916015625 = (624022074925873210299233718589211534447489605646981277113455605475407897413430502485376307679830632703602647049 : Int) * 1507987939452603752662005459760336768425313861423754389033651250947447855682842720083258202344555419983410823803503916015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F04LogP4 * (q11EdgeS005G014082F04LogY ^ 2)) = q11EdgeS005G014082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F04LogY ^ 2) 4 q11EdgeS005G014082F04LogP4 q11EdgeS005G014082F04LogP5 q11EdgeS005G014082F04LogP4_exact hBridge19
theorem q11EdgeS005G014082F04LogP6_exact : (q11EdgeS005G014082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082F04LogP6 := by
  have hBridge1 : q11EdgeS005G014082F04LogP6 = N3.frac (8999946833116309802686229074077230923015941946111711670973183662624840838355745596956217039373079665634234564148539781143575552961841) (6517446003928072843458105081621315574184104544225602579185848346146946030716822150782947235411037608171686311251774547170333739888159209804931640625) := by simp only [q11EdgeS005G014082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F04LogP5 = N3.frac (624022074925873210299233718589211534447489605646981277113455605475407897413430502485376307679830632703602647049) (1507987939452603752662005459760336768425313861423754389033651250947447855682842720083258202344555419983410823803503916015625) := by simp only [q11EdgeS005G014082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge10 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge9.trans hBridge8
  have hInt11 : (1507987939452603752662005459760336768425313861423754389033651250947447855682842720083258202344555419983410823803503916015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6517446003928072843458105081621315574184104544225602579185848346146946030716822150782947235411037608171686311251774547170333739888159209804931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (624022074925873210299233718589211534447489605646981277113455605475407897413430502485376307679830632703602647049 : Int) * (14422481503054843141609 : Int) * (6517446003928072843458105081621315574184104544225602579185848346146946030716822150782947235411037608171686311251774547170333739888159209804931640625 : Int) = (8999946833116309802686229074077230923015941946111711670973183662624840838355745596956217039373079665634234564148539781143575552961841 : Int) * 1507987939452603752662005459760336768425313861423754389033651250947447855682842720083258202344555419983410823803503916015625 * 4321948361399953342914025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F04LogP5 * (q11EdgeS005G014082F04LogY ^ 2)) = N3.frac (8999946833116309802686229074077230923015941946111711670973183662624840838355745596956217039373079665634234564148539781143575552961841) (6517446003928072843458105081621315574184104544225602579185848346146946030716822150782947235411037608171686311251774547170333739888159209804931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6517446003928072843458105081621315574184104544225602579185848346146946030716822150782947235411037608171686311251774547170333739888159209804931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6517446003928072843458105081621315574184104544225602579185848346146946030716822150782947235411037608171686311251774547170333739888159209804931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8999946833116309802686229074077230923015941946111711670973183662624840838355745596956217039373079665634234564148539781143575552961841 : Int) * 6517446003928072843458105081621315574184104544225602579185848346146946030716822150782947235411037608171686311251774547170333739888159209804931640625 = (8999946833116309802686229074077230923015941946111711670973183662624840838355745596956217039373079665634234564148539781143575552961841 : Int) * 6517446003928072843458105081621315574184104544225602579185848346146946030716822150782947235411037608171686311251774547170333739888159209804931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F04LogP5 * (q11EdgeS005G014082F04LogY ^ 2)) = q11EdgeS005G014082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F04LogY ^ 2) 5 q11EdgeS005G014082F04LogP5 q11EdgeS005G014082F04LogP6 q11EdgeS005G014082F04LogP5_exact hBridge19
def q11EdgeS005G014082F04LogPositive : QI := ⟨((1841722123127 : Rat) / 549755813888), ((230215265391 : Rat) / 68719476736)⟩
theorem q11EdgeS005G014082F04LogPositive_exact : logPos q11EdgeS005G014082F04LogArgument q11EdgeS005G014082F04LogK = q11EdgeS005G014082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082F04LogArgument q11EdgeS005G014082F04LogK q11EdgeS005G014082F04LogDown q11EdgeS005G014082F04LogUp q11EdgeS005G014082F04LogY q11EdgeS005G014082F04LogH0 q11EdgeS005G014082F04LogP6 q11EdgeS005G014082F04LogPositive
    q11EdgeS005G014082F04LogDown_exact q11EdgeS005G014082F04LogUp_exact q11EdgeS005G014082F04LogY_exact q11EdgeS005G014082F04LogH0_exact q11EdgeS005G014082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F04LogDown = N3.frac (979417991379) (1099511627776) := by simp only [q11EdgeS005G014082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082F04LogUp = N3.frac (244854497845) (274877906944) := by simp only [q11EdgeS005G014082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082F04LogY = N3.frac (-120093636397) (2078929619155) := by simp only [q11EdgeS005G014082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082F04LogH0 = N3.frac (149457202044264934931361450642611252959324259122875450633504634368506440820045496832920306201232118847375363794716868344491716) (149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875) := by simp only [q11EdgeS005G014082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082F04LogP6 = N3.frac (8999946833116309802686229074077230923015941946111711670973183662624840838355745596956217039373079665634234564148539781143575552961841) (6517446003928072843458105081621315574184104544225602579185848346146946030716822150782947235411037608171686311251774547170333739888159209804931640625) := by simp only [q11EdgeS005G014082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (979417991379 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2078929619155 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-120093636397 : Int) * 1 < (0 : Int) * 2078929619155 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G014082F04LogY) = N3.frac (120093636397) (2078929619155) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-120093636397) (2078929619155))
  have hInt18 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-120093636397 : Int) * (149457202044264934931361450642611252959324259122875450633504634368506440820045496832920306201232118847375363794716868344491716 : Int) * (310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625 : Int) = (-17948858879216918194783786205656217807517677805924014513497628865665842211795142405649946312608674394254587677338325736525907479082587252 : Int) * 2078929619155 * 149290806005807771513538540516273340074106072280951684514331473843797337712601429288242562032110986578357671556546887685546875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogH0) = N3.frac (-17948858879216918194783786205656217807517677805924014513497628865665842211795142405649946312608674394254587677338325736525907479082587252) (310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-17948858879216918194783786205656217807517677805924014513497628865665842211795142405649946312608674394254587677338325736525907479082587252 : Int) * (310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625 : Int) = (-35897717758433836389567572411312435615035355611848029026995257731331684423590284811299892625217348788509175354676651473051814958165174504 : Int) * 1 * 310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogH0)) = N3.frac (-35897717758433836389567572411312435615035355611848029026995257731331684423590284811299892625217348788509175354676651473051814958165174504) (310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6517446003928072843458105081621315574184104544225602579185848346146946030716822150782947235411037608171686311251774547170333739888159209804931640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13549311538809465110463456330532971776568630609981636824347221432220857123304462005579060481181528544639745938904778450666744504779937658333772277485340576171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (120093636397 : Int) * (8999946833116309802686229074077230923015941946111711670973183662624840838355745596956217039373079665634234564148539781143575552961841 : Int) * (13549311538809465110463456330532971776568630609981636824347221432220857123304462005579060481181528544639745938904778450666744504779937658333772277485340576171875 : Int) = (1080836342568601747854206808301280948765281230710800469357154817916768354261491563056693639055086462194792102142264508375146519309897549469726877 : Int) * 2078929619155 * 6517446003928072843458105081621315574184104544225602579185848346146946030716822150782947235411037608171686311251774547170333739888159209804931640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G014082F04LogY) * q11EdgeS005G014082F04LogP6) = N3.frac (1080836342568601747854206808301280948765281230710800469357154817916768354261491563056693639055086462194792102142264508375146519309897549469726877) (13549311538809465110463456330532971776568630609981636824347221432220857123304462005579060481181528544639745938904778450666744504779937658333772277485340576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2078929619155 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-120093636397 : Int) * (-120093636397 : Int) * (4321948361399953342914025 : Int) = (14422481503054843141609 : Int) * 2078929619155 * 2078929619155 := by decide +kernel
  have hBridge37 : (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) = N3.frac (14422481503054843141609) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G014082F04LogY ^ 2) = (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogY) := pow_two q11EdgeS005G014082F04LogY
  have hBridge39 : (q11EdgeS005G014082F04LogY ^ 2) = N3.frac (14422481503054843141609) (4321948361399953342914025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4321948361399953342914025 - (14422481503054843141609 : Int) * 1) * (4321948361399953342914025 : Int) = (4307525879896898499772416 : Int) * 1 * 4321948361399953342914025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G014082F04LogY ^ 2)) = N3.frac (4307525879896898499772416) (4321948361399953342914025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13549311538809465110463456330532971776568630609981636824347221432220857123304462005579060481181528544639745938904778450666744504779937658333772277485340576171875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4321948361399953342914025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (13504097047865313966958588046523467082872709485632986096708782820455038065655532901175498079760481514277971464440889175496174235645695070855459189555200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4307525879896898499772416 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1080836342568601747854206808301280948765281230710800469357154817916768354261491563056693639055086462194792102142264508375146519309897549469726877 : Int) * 4321948361399953342914025 * (13504097047865313966958588046523467082872709485632986096708782820455038065655532901175498079760481514277971464440889175496174235645695070855459189555200000000000 : Int) = (1080836342568601747854206808301280948765281230710800469357154817916768354261491563056693639055086462194792102142264508375146519309897549469726877 : Int) * 13549311538809465110463456330532971776568630609981636824347221432220857123304462005579060481181528544639745938904778450666744504779937658333772277485340576171875 * (4307525879896898499772416 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G014082F04LogY) * q11EdgeS005G014082F04LogP6) / ((1 : Rat) - (q11EdgeS005G014082F04LogY ^ 2))) = N3.frac (1080836342568601747854206808301280948765281230710800469357154817916768354261491563056693639055086462194792102142264508375146519309897549469726877) (13504097047865313966958588046523467082872709485632986096708782820455038065655532901175498079760481514277971464440889175496174235645695070855459189555200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (13504097047865313966958588046523467082872709485632986096708782820455038065655532901175498079760481514277971464440889175496174235645695070855459189555200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6752048523932656983479294023261733541436354742816493048354391410227519032827766450587749039880240757138985732220444587748087117822847535427729594777600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1080836342568601747854206808301280948765281230710800469357154817916768354261491563056693639055086462194792102142264508375146519309897549469726877 : Int) * (6752048523932656983479294023261733541436354742816493048354391410227519032827766450587749039880240757138985732220444587748087117822847535427729594777600000000000 : Int) = (1080836342568601747854206808301280948765281230710800469357154817916768354261491563056693639055086462194792102142264508375146519309897549469726877 : Int) * 1 * 13504097047865313966958588046523467082872709485632986096708782820455038065655532901175498079760481514277971464440889175496174235645695070855459189555200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G014082F04LogY) * q11EdgeS005G014082F04LogP6) / ((1 : Rat) - (q11EdgeS005G014082F04LogY ^ 2)))) = N3.frac (1080836342568601747854206808301280948765281230710800469357154817916768354261491563056693639055086462194792102142264508375146519309897549469726877) (6752048523932656983479294023261733541436354742816493048354391410227519032827766450587749039880240757138985732220444587748087117822847535427729594777600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G014082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G014082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G014082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G014082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((244854497845 : Int) * 1099511627776 - (979417991379 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G014082F04LogUp - q11EdgeS005G014082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (979417991379 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (979417991379 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (979417991379 : Int) = (1 : Int) * 1099511627776 * (979417991379 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082F04LogUp - q11EdgeS005G014082F04LogDown) / q11EdgeS005G014082F04LogDown) = N3.frac (1) (979417991379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6752048523932656983479294023261733541436354742816493048354391410227519032827766450587749039880240757138985732220444587748087117822847535427729594777600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (44563520257955536090963340553527441373479941302588854119138983307501625616663258573879143663209588997117305832654934279137374977630793733823015325532160000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-35897717758433836389567572411312435615035355611848029026995257731331684423590284811299892625217348788509175354676651473051814958165174504 : Int) * 6752048523932656983479294023261733541436354742816493048354391410227519032827766450587749039880240757138985732220444587748087117822847535427729594777600000000000 - (1080836342568601747854206808301280948765281230710800469357154817916768354261491563056693639055086462194792102142264508375146519309897549469726877 : Int) * 310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625) * (44563520257955536090963340553527441373479941302588854119138983307501625616663258573879143663209588997117305832654934279137374977630793733823015325532160000000000 : Int) = (-5154344942456281465523433212426466300756609319548225937427660537239355894406513315475105462744791616627891037183714199041092424529089400698489862838385864386777 : Int) * 310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625 * 6752048523932656983479294023261733541436354742816493048354391410227519032827766450587749039880240757138985732220444587748087117822847535427729594777600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F04LogY) * q11EdgeS005G014082F04LogP6) / ((1 : Rat) - (q11EdgeS005G014082F04LogY ^ 2))))) = N3.frac (-5154344942456281465523433212426466300756609319548225937427660537239355894406513315475105462744791616627891037183714199041092424529089400698489862838385864386777) (44563520257955536090963340553527441373479941302588854119138983307501625616663258573879143663209588997117305832654934279137374977630793733823015325532160000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G014082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (44563520257955536090963340553527441373479941302588854119138983307501625616663258573879143663209588997117305832654934279137374977630793733823015325532160000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (435190627519097032138313872593041419662890051783094278507216633862320562662727134510538512336031142549973689772020842569700927515925720056865384038400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5154344942456281465523433212426466300756609319548225937427660537239355894406513315475105462744791616627891037183714199041092424529089400698489862838385864386777 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 44563520257955536090963340553527441373479941302588854119138983307501625616663258573879143663209588997117305832654934279137374977630793733823015325532160000000000) * (435190627519097032138313872593041419662890051783094278507216633862320562662727134510538512336031142549973689772020842569700927515925720056865384038400000000000000000000 : Int) = (1457920382526202649086251789934300300993188156602485299577546491361850900999530851569977087483685219308798760252823501190066982957270857291016795424538798105589985907439 : Int) * 44563520257955536090963340553527441373479941302588854119138983307501625616663258573879143663209588997117305832654934279137374977630793733823015325532160000000000 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F04LogY) * q11EdgeS005G014082F04LogP6) / ((1 : Rat) - (q11EdgeS005G014082F04LogY ^ 2))))) + ((q11EdgeS005G014082F04LogK : Rat) * L2.lo)) = N3.frac (1457920382526202649086251789934300300993188156602485299577546491361850900999530851569977087483685219308798760252823501190066982957270857291016795424538798105589985907439) (435190627519097032138313872593041419662890051783094278507216633862320562662727134510538512336031142549973689772020842569700927515925720056865384038400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6752048523932656983479294023261733541436354742816493048354391410227519032827766450587749039880240757138985732220444587748087117822847535427729594777600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (222817601289777680454816702767637206867399706512944270595694916537508128083316292869395718316047944985586529163274671395686874888153968669115076627660800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-35897717758433836389567572411312435615035355611848029026995257731331684423590284811299892625217348788509175354676651473051814958165174504 : Int) * 6752048523932656983479294023261733541436354742816493048354391410227519032827766450587749039880240757138985732220444587748087117822847535427729594777600000000000 + (1080836342568601747854206808301280948765281230710800469357154817916768354261491563056693639055086462194792102142264508375146519309897549469726877 : Int) * 310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625) * (222817601289777680454816702767637206867399706512944270595694916537508128083316292869395718316047944985586529163274671395686874888153968669115076627660800000000000 : Int) = (-25771724712281335992418556534416973126133698713198511178577075773365801899814584070664146055280796341359277550212066138926720733187894243822174860953664319960003 : Int) * 310365078472996937150779935961910671960141136324111787648334842057515443249861408234514772204677956208036430694424597263014524241650390625 * 6752048523932656983479294023261733541436354742816493048354391410227519032827766450587749039880240757138985732220444587748087117822847535427729594777600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F04LogY) * q11EdgeS005G014082F04LogP6) / ((1 : Rat) - (q11EdgeS005G014082F04LogY ^ 2))))) = N3.frac (-25771724712281335992418556534416973126133698713198511178577075773365801899814584070664146055280796341359277550212066138926720733187894243822174860953664319960003) (222817601289777680454816702767637206867399706512944270595694916537508128083316292869395718316047944985586529163274671395686874888153968669115076627660800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (222817601289777680454816702767637206867399706512944270595694916537508128083316292869395718316047944985586529163274671395686874888153968669115076627660800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (979417991379 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (222817601289777680454816702767637206867399706512944270595694916537508128083316292869395718316047944985586529163274671395686874888153968669115076627660800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-25771724712281335992418556534416973126133698713198511178577075773365801899814584070664146055280796341359277550212066138926720733187894243822174860953664319960003 : Int) * 979417991379 + (1 : Int) * 222817601289777680454816702767637206867399706512944270595694916537508128083316292869395718316047944985586529163274671395686874888153968669115076627660800000000000) * (222817601289777680454816702767637206867399706512944270595694916537508128083316292869395718316047944985586529163274671395686874888153968669115076627660800000000000 : Int) = (-25771724712053835983994109308531828849508737751023844017650127458196061970983547623982870542977906349671088683630624151989696867198327354522396705638464319960003 : Int) * 222817601289777680454816702767637206867399706512944270595694916537508128083316292869395718316047944985586529163274671395686874888153968669115076627660800000000000 * 979417991379 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F04LogY) * q11EdgeS005G014082F04LogP6) / ((1 : Rat) - (q11EdgeS005G014082F04LogY ^ 2))))) + ((q11EdgeS005G014082F04LogUp - q11EdgeS005G014082F04LogDown) / q11EdgeS005G014082F04LogDown)) = N3.frac (-25771724712053835983994109308531828849508737751023844017650127458196061970983547623982870542977906349671088683630624151989696867198327354522396705638464319960003) (222817601289777680454816702767637206867399706512944270595694916537508128083316292869395718316047944985586529163274671395686874888153968669115076627660800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G014082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (222817601289777680454816702767637206867399706512944270595694916537508128083316292869395718316047944985586529163274671395686874888153968669115076627660800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (435190627519097032138313872593041419662890051783094278507216633862320562662727134510538512336031142549973689772020842569700927515925720056865384038400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-25771724712053835983994109308531828849508737751023844017650127458196061970983547623982870542977906349671088683630624151989696867198327354522396705638464319960003 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 222817601289777680454816702767637206867399706512944270595694916537508128083316292869395718316047944985586529163274671395686874888153968669115076627660800000000000) * (435190627519097032138313872593041419662890051783094278507216633862320562662727134510538512336031142549973689772020842569700927515925720056865384038400000000000000000000 : Int) = (1457920382526647124368941525793771767900509235431695205249080033862955273761303299882633723052362237273281856139284803080972642920676117068259934063199413037854551108881 : Int) * 222817601289777680454816702767637206867399706512944270595694916537508128083316292869395718316047944985586529163274671395686874888153968669115076627660800000000000 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F04LogY) * q11EdgeS005G014082F04LogP6) / ((1 : Rat) - (q11EdgeS005G014082F04LogY ^ 2))))) + ((q11EdgeS005G014082F04LogUp - q11EdgeS005G014082F04LogDown) / q11EdgeS005G014082F04LogDown)) + ((q11EdgeS005G014082F04LogK : Rat) * L2.hi)) = N3.frac (1457920382526647124368941525793771767900509235431695205249080033862955273761303299882633723052362237273281856139284803080972642920676117068259934063199413037854551108881) (435190627519097032138313872593041419662890051783094278507216633862320562662727134510538512336031142549973689772020842569700927515925720056865384038400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (435190627519097032138313872593041419662890051783094278507216633862320562662727134510538512336031142549973689772020842569700927515925720056865384038400000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3683444246254 : Int) * 435190627519097032138313872593041419662890051783094278507216633862320562662727134510538512336031142549973689772020842569700927515925720056865384038400000000000000000000 ≤ (1457920382526202649086251789934300300993188156602485299577546491361850900999530851569977087483685219308798760252823501190066982957270857291016795424538798105589985907439 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1457920382526202649086251789934300300993188156602485299577546491361850900999530851569977087483685219308798760252823501190066982957270857291016795424538798105589985907439 : Int) * 1099511627776 < ((3683444246254 : Int)+1) * 435190627519097032138313872593041419662890051783094278507216633862320562662727134510538512336031142549973689772020842569700927515925720056865384038400000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F04LogY) * q11EdgeS005G014082F04LogP6) / ((1 : Rat) - (q11EdgeS005G014082F04LogY ^ 2))))) + ((q11EdgeS005G014082F04LogK : Rat) * L2.lo))) = N3.frac (3683444246254) 1099511627776 := root129_rdn_cert (3683444246254 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (435190627519097032138313872593041419662890051783094278507216633862320562662727134510538512336031142549973689772020842569700927515925720056865384038400000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3683444246256 : Int)-1) * 435190627519097032138313872593041419662890051783094278507216633862320562662727134510538512336031142549973689772020842569700927515925720056865384038400000000000000000000 < (1457920382526647124368941525793771767900509235431695205249080033862955273761303299882633723052362237273281856139284803080972642920676117068259934063199413037854551108881 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1457920382526647124368941525793771767900509235431695205249080033862955273761303299882633723052362237273281856139284803080972642920676117068259934063199413037854551108881 : Int) * 1099511627776 ≤ (3683444246256 : Int) * 435190627519097032138313872593041419662890051783094278507216633862320562662727134510538512336031142549973689772020842569700927515925720056865384038400000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F04LogY) * q11EdgeS005G014082F04LogP6) / ((1 : Rat) - (q11EdgeS005G014082F04LogY ^ 2))))) + ((q11EdgeS005G014082F04LogUp - q11EdgeS005G014082F04LogDown) / q11EdgeS005G014082F04LogDown)) + ((q11EdgeS005G014082F04LogK : Rat) * L2.hi))) = N3.frac (3683444246256) 1099511627776 := root129_rup_cert (3683444246256 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G014082F04LogPositive.lo = N3.frac (1841722123127) (549755813888) := by simp only [q11EdgeS005G014082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G014082F04LogPositive.hi = N3.frac (230215265391) (68719476736) := by simp only [q11EdgeS005G014082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3683444246254 : Int) * 549755813888 = (1841722123127 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F04LogY) * q11EdgeS005G014082F04LogP6) / ((1 : Rat) - (q11EdgeS005G014082F04LogY ^ 2))))) + ((q11EdgeS005G014082F04LogK : Rat) * L2.lo))) = q11EdgeS005G014082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3683444246256 : Int) * 68719476736 = (230215265391 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G014082F04LogY * q11EdgeS005G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F04LogY) * q11EdgeS005G014082F04LogP6) / ((1 : Rat) - (q11EdgeS005G014082F04LogY ^ 2))))) + ((q11EdgeS005G014082F04LogUp - q11EdgeS005G014082F04LogDown) / q11EdgeS005G014082F04LogDown)) + ((q11EdgeS005G014082F04LogK : Rat) * L2.hi))) = q11EdgeS005G014082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G014082F04LogValue : QI := ⟨((1841722123127 : Rat) / 549755813888), ((230215265391 : Rat) / 68719476736)⟩
theorem q11EdgeS005G014082F04LogValue_exact : logI q11EdgeS005G014082F04LogArgument = q11EdgeS005G014082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082F04LogArgument q11EdgeS005G014082F04LogK q11EdgeS005G014082F04LogPositive q11EdgeS005G014082F04LogValue q11EdgeS005G014082F04LogK_exact q11EdgeS005G014082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F04LogArgument = N3.frac (1477430888598845102347670609267519987899001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830923299199166392004419872000025000000 < (1477430888598845102347670609267519987899001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082F04LogPositive.lo = N3.frac (1841722123127) (549755813888) := by simp only [q11EdgeS005G014082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082F04LogPositive.hi = N3.frac (230215265391) (68719476736) := by simp only [q11EdgeS005G014082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082F04LogValue.lo = N3.frac (1841722123127) (549755813888) := by simp only [q11EdgeS005G014082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082F04LogValue.hi = N3.frac (230215265391) (68719476736) := by simp only [q11EdgeS005G014082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1841722123127 : Int) * 549755813888 = (1841722123127 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082F04LogPositive.lo = q11EdgeS005G014082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (230215265391 : Int) * 68719476736 = (230215265391 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082F04LogPositive.hi = q11EdgeS005G014082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082F04AtanMagnitude : Rat := ((1190027494432722581749 : Rat) / 247518587368750000000)
def q11EdgeS005G014082F04AtanReduced : Rat := ((247518587368750000000 : Rat) / 1190027494432722581749)
def q11EdgeS005G014082F04AtanRatio : Rat := ((-199953144957722581749 : Rat) / 5007628565099640326996)
def q11EdgeS005G014082F04AtanDown : Rat := ((-43903177929 : Rat) / 1099511627776)
def q11EdgeS005G014082F04AtanUp : Rat := ((-5487897241 : Rat) / 137438953472)
def q11EdgeS005G014082F04AtanIndex : Nat := 1
theorem q11EdgeS005G014082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082F04AtanArgument = q11EdgeS005G014082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082F04AtanArgument = N3.frac (1190027494432722581749) (247518587368750000000) := by simp only [q11EdgeS005G014082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 247518587368750000000 ≤ (1190027494432722581749 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G014082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082F04AtanMagnitude = N3.frac (1190027494432722581749) (247518587368750000000) := by simp only [q11EdgeS005G014082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1190027494432722581749 : Int) * 247518587368750000000 = (1190027494432722581749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082F04AtanArgument = q11EdgeS005G014082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082F04AtanMagnitude = q11EdgeS005G014082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G014082F04AtanMagnitude = N3.frac (1190027494432722581749) (247518587368750000000) := by simp only [q11EdgeS005G014082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 247518587368750000000 < (1190027494432722581749 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G014082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1190027494432722581749 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1190027494432722581749 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 247518587368750000000 * (1190027494432722581749 : Int) = (247518587368750000000 : Int) * 1 * (1190027494432722581749 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G014082F04AtanMagnitude) = N3.frac (247518587368750000000) (1190027494432722581749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G014082F04AtanReduced = N3.frac (247518587368750000000) (1190027494432722581749) := by simp only [q11EdgeS005G014082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1190027494432722581749 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1190027494432722581749 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (247518587368750000000 : Int) * 1190027494432722581749 = (247518587368750000000 : Int) * 1190027494432722581749 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G014082F04AtanMagnitude) = q11EdgeS005G014082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G014082F04AtanIndex_exact : atIdx q11EdgeS005G014082F04AtanReduced = q11EdgeS005G014082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G014082F04AtanReduced = N3.frac (247518587368750000000) (1190027494432722581749) := by simp only [q11EdgeS005G014082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1190027494432722581749 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1190027494432722581749 ≤ (247518587368750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1190027494432722581749 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (247518587368750000000 : Int) * 8 < (3 : Int) * 1190027494432722581749 := by decide +kernel
  have hBridge25 : q11EdgeS005G014082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G014082F04AtanIndex]
theorem q11EdgeS005G014082F04AtanRatio_exact : (q11EdgeS005G014082F04AtanReduced - (q11EdgeS005G014082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082F04AtanReduced * ((q11EdgeS005G014082F04AtanIndex : Rat) / 4)) = q11EdgeS005G014082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G014082F04AtanReduced = N3.frac (247518587368750000000) (1190027494432722581749) := by simp only [q11EdgeS005G014082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G014082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G014082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G014082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1190027494432722581749 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4760109977730890326996 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((247518587368750000000 : Int) * 4 - (1 : Int) * 1190027494432722581749) * (4760109977730890326996 : Int) = (-199953144957722581749 : Int) * 1190027494432722581749 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082F04AtanReduced - ((q11EdgeS005G014082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-199953144957722581749) (4760109977730890326996) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1190027494432722581749 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1190027494432722581749 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (247518587368750000000 : Int) * (1 : Int) * (1190027494432722581749 : Int) = (61879646842187500000 : Int) * 1190027494432722581749 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F04AtanReduced * ((q11EdgeS005G014082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (61879646842187500000) (1190027494432722581749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1190027494432722581749 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1190027494432722581749 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1190027494432722581749 + (61879646842187500000 : Int) * 1) * (1190027494432722581749 : Int) = (1251907141274910081749 : Int) * 1 * 1190027494432722581749 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082F04AtanReduced * ((q11EdgeS005G014082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1251907141274910081749) (1190027494432722581749) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4760109977730890326996 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1190027494432722581749 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5007628565099640326996 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1251907141274910081749 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-199953144957722581749 : Int) * 1190027494432722581749 * (5007628565099640326996 : Int) = (-199953144957722581749 : Int) * 4760109977730890326996 * (1251907141274910081749 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082F04AtanReduced - ((q11EdgeS005G014082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082F04AtanReduced * ((q11EdgeS005G014082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-199953144957722581749) (5007628565099640326996) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082F04AtanRatio = N3.frac (-199953144957722581749) (5007628565099640326996) := by simp only [q11EdgeS005G014082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (5007628565099640326996 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5007628565099640326996 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-199953144957722581749 : Int) * 5007628565099640326996 = (-199953144957722581749 : Int) * 5007628565099640326996 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082F04AtanReduced - ((q11EdgeS005G014082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082F04AtanReduced * ((q11EdgeS005G014082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082F04AtanDown_exact : rdn q11EdgeS005G014082F04AtanRatio = q11EdgeS005G014082F04AtanDown := by
  have hBridge1 : q11EdgeS005G014082F04AtanRatio = N3.frac (-199953144957722581749) (5007628565099640326996) := by simp only [q11EdgeS005G014082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5007628565099640326996 : Nat) := by decide +kernel
  have hInt3 : (-43903177929 : Int) * 5007628565099640326996 ≤ (-199953144957722581749 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-199953144957722581749 : Int) * 1099511627776 < ((-43903177929 : Int)+1) * 5007628565099640326996 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082F04AtanRatio) = N3.frac (-43903177929) 1099511627776 := root129_rdn_cert (-43903177929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-43903177929 : Int) * 1099511627776 = (-43903177929 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082F04AtanRatio) = q11EdgeS005G014082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082F04AtanUp_exact : rup q11EdgeS005G014082F04AtanRatio = q11EdgeS005G014082F04AtanUp := by
  have hBridge1 : q11EdgeS005G014082F04AtanRatio = N3.frac (-199953144957722581749) (5007628565099640326996) := by simp only [q11EdgeS005G014082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5007628565099640326996 : Nat) := by decide +kernel
  have hInt3 : ((-43903177928 : Int)-1) * 5007628565099640326996 < (-199953144957722581749 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-199953144957722581749 : Int) * 1099511627776 ≤ (-43903177928 : Int) * 5007628565099640326996 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082F04AtanRatio) = N3.frac (-43903177928) 1099511627776 := root129_rup_cert (-43903177928 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082F04AtanUp = N3.frac (-5487897241) (137438953472) := by simp only [q11EdgeS005G014082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-43903177928 : Int) * 137438953472 = (-5487897241 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082F04AtanRatio) = q11EdgeS005G014082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082F04AtanH0 : Rat := ((993638347846381454219897311618870145579738032909396797984651033585794263016953679475472177818467746512027058587058879944877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G014082F04AtanH1 : Rat := ((821569215039241288949015825910263548629952555744747834161878098428138285748125083605035665834930089 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G014082F04AtanH2 : Rat := ((135892479309471861134780374219324235396406300194740584757961748359297678477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G014082F04AtanH3 : Rat := ((16056607936373720108936843879436123389551866007655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G014082F04AtanH4 : Rat := ((13280836614470532027206567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G014082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082F04AtanP1 : Rat := ((1927489032265432729041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G014082F04AtanP2 : Rat := ((3715213969503534371991165290270152924779681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G014082F04AtanP3 : Rat := ((7161034178737384370144548774147377155613677758931470721495415921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G014082F04AtanP4 : Rat := ((13802814839194208826639986125775761083784190575869588475971486011711995980482390461761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G014082F04AtanP5 : Rat := ((26604774216937400042481093088322853960225497327664037205832933063211011380996765665802406377260570384701201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G014082F04AtanP6 : Rat := ((51280410509045005038399968853448214154350708322170090118516222884865382804980017557607997488844905714356760927502935016780278241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G014082F04AtanH6_exact : hsum (-q11EdgeS005G014082F04AtanDown ^ 2) 6 0 = q11EdgeS005G014082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge8 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (-1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082F04AtanH5_exact : hsum (-q11EdgeS005G014082F04AtanDown ^ 2) 5 1 = q11EdgeS005G014082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge8 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (-1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1927489032265432729041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH6)) = q11EdgeS005G014082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F04AtanDown ^ 2) 5 0 q11EdgeS005G014082F04AtanH6 q11EdgeS005G014082F04AtanH5 q11EdgeS005G014082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4099099742fbe5bb : q11EdgeS005G014082F04AtanH4 = N3.frac (13280836614470532027206567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanH4_exact : hsum (-q11EdgeS005G014082F04AtanDown ^ 2) 4 2 = q11EdgeS005G014082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge8 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (-1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F04AtanH4 = N3.frac (13280836614470532027206567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4099099742fbe5bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1927489032265432729041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1927489032265432729041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH5) = N3.frac (-1927489032265432729041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1927489032265432729041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280836614470532027206567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH5)) = N3.frac (13280836614470532027206567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280836614470532027206567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280836614470532027206567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH5)) = q11EdgeS005G014082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F04AtanDown ^ 2) 4 1 q11EdgeS005G014082F04AtanH5 q11EdgeS005G014082F04AtanH4 q11EdgeS005G014082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_85193b18a7c847b4 : q11EdgeS005G014082F04AtanH3 = N3.frac (16056607936373720108936843879436123389551866007655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanH3_exact : hsum (-q11EdgeS005G014082F04AtanDown ^ 2) 3 3 = q11EdgeS005G014082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge8 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (-1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F04AtanH3 = N3.frac (16056607936373720108936843879436123389551866007655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85193b18a7c847b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F04AtanH4 = N3.frac (13280836614470532027206567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4099099742fbe5bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1927489032265432729041 : Int) * (13280836614470532027206567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2844296323744570186241325777569975237627423583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH4) = N3.frac (-2844296323744570186241325777569975237627423583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2844296323744570186241325777569975237627423583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16056607936373720108936843879436123389551866007655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH4)) = N3.frac (16056607936373720108936843879436123389551866007655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16056607936373720108936843879436123389551866007655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16056607936373720108936843879436123389551866007655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH4)) = q11EdgeS005G014082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F04AtanDown ^ 2) 3 2 q11EdgeS005G014082F04AtanH4 q11EdgeS005G014082F04AtanH3 q11EdgeS005G014082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6980bd8aeac5a997 : q11EdgeS005G014082F04AtanH2 = N3.frac (135892479309471861134780374219324235396406300194740584757961748359297678477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanH2_exact : hsum (-q11EdgeS005G014082F04AtanDown ^ 2) 2 4 = q11EdgeS005G014082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge8 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (-1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F04AtanH2 = N3.frac (135892479309471861134780374219324235396406300194740584757961748359297678477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6980bd8aeac5a997
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F04AtanH3 = N3.frac (16056607936373720108936843879436123389551866007655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85193b18a7c847b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1927489032265432729041 : Int) * (16056607936373720108936843879436123389551866007655 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-30948935692746448626706667576098064461991972936415003480385828046808855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH3) = N3.frac (-30948935692746448626706667576098064461991972936415003480385828046808855) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-30948935692746448626706667576098064461991972936415003480385828046808855 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135892479309471861134780374219324235396406300194740584757961748359297678477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH3)) = N3.frac (135892479309471861134780374219324235396406300194740584757961748359297678477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135892479309471861134780374219324235396406300194740584757961748359297678477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135892479309471861134780374219324235396406300194740584757961748359297678477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH3)) = q11EdgeS005G014082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F04AtanDown ^ 2) 2 3 q11EdgeS005G014082F04AtanH3 q11EdgeS005G014082F04AtanH2 q11EdgeS005G014082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aad8a112f2d0b602 : q11EdgeS005G014082F04AtanH1 = N3.frac (821569215039241288949015825910263548629952555744747834161878098428138285748125083605035665834930089) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanH1_exact : hsum (-q11EdgeS005G014082F04AtanDown ^ 2) 1 5 = q11EdgeS005G014082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge8 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (-1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F04AtanH1 = N3.frac (821569215039241288949015825910263548629952555744747834161878098428138285748125083605035665834930089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aad8a112f2d0b602
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F04AtanH2 = N3.frac (135892479309471861134780374219324235396406300194740584757961748359297678477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6980bd8aeac5a997
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1927489032265432729041 : Int) * (135892479309471861134780374219324235396406300194740584757961748359297678477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-261931263436364257689176988338005164029561787521160755910973527805436225807176051268245878550557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH2) = N3.frac (-261931263436364257689176988338005164029561787521160755910973527805436225807176051268245878550557) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-261931263436364257689176988338005164029561787521160755910973527805436225807176051268245878550557 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821569215039241288949015825910263548629952555744747834161878098428138285748125083605035665834930089 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH2)) = N3.frac (821569215039241288949015825910263548629952555744747834161878098428138285748125083605035665834930089) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821569215039241288949015825910263548629952555744747834161878098428138285748125083605035665834930089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821569215039241288949015825910263548629952555744747834161878098428138285748125083605035665834930089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH2)) = q11EdgeS005G014082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F04AtanDown ^ 2) 1 4 q11EdgeS005G014082F04AtanH2 q11EdgeS005G014082F04AtanH1 q11EdgeS005G014082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ffb39970da10255f : q11EdgeS005G014082F04AtanH0 = N3.frac (993638347846381454219897311618870145579738032909396797984651033585794263016953679475472177818467746512027058587058879944877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanH0_exact : hsum (-q11EdgeS005G014082F04AtanDown ^ 2) 0 6 = q11EdgeS005G014082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge8 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (-1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F04AtanH0 = N3.frac (993638347846381454219897311618870145579738032909396797984651033585794263016953679475472177818467746512027058587058879944877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ffb39970da10255f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F04AtanH1 = N3.frac (821569215039241288949015825910263548629952555744747834161878098428138285748125083605035665834930089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aad8a112f2d0b602
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1927489032265432729041 : Int) * (821569215039241288949015825910263548629952555744747834161878098428138285748125083605035665834930089 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-527855217078352797631569602289426037198697329854254455152818682355071459530180456941283194385318590795662622448905004883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH1) = N3.frac (-527855217078352797631569602289426037198697329854254455152818682355071459530180456941283194385318590795662622448905004883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-527855217078352797631569602289426037198697329854254455152818682355071459530180456941283194385318590795662622448905004883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993638347846381454219897311618870145579738032909396797984651033585794263016953679475472177818467746512027058587058879944877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH1)) = N3.frac (993638347846381454219897311618870145579738032909396797984651033585794263016953679475472177818467746512027058587058879944877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993638347846381454219897311618870145579738032909396797984651033585794263016953679475472177818467746512027058587058879944877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993638347846381454219897311618870145579738032909396797984651033585794263016953679475472177818467746512027058587058879944877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082F04AtanDown ^ 2)) * q11EdgeS005G014082F04AtanH1)) = q11EdgeS005G014082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F04AtanDown ^ 2) 0 5 q11EdgeS005G014082F04AtanH1 q11EdgeS005G014082F04AtanH0 q11EdgeS005G014082F04AtanH1_exact hBridge33
theorem q11EdgeS005G014082F04AtanP0_exact : (q11EdgeS005G014082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G014082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e891b38e7d51cf99 : q11EdgeS005G014082F04AtanP1 = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanP1_exact : (q11EdgeS005G014082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G014082F04AtanP1 = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e891b38e7d51cf99
  have hBridge2 : q11EdgeS005G014082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge10 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1927489032265432729041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F04AtanP0 * (q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1927489032265432729041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1927489032265432729041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F04AtanP0 * (q11EdgeS005G014082F04AtanDown ^ 2)) = q11EdgeS005G014082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F04AtanDown ^ 2) 0 q11EdgeS005G014082F04AtanP0 q11EdgeS005G014082F04AtanP1 q11EdgeS005G014082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9c864dba0a9dc390 : q11EdgeS005G014082F04AtanP2 = N3.frac (3715213969503534371991165290270152924779681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanP2_exact : (q11EdgeS005G014082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G014082F04AtanP2 = N3.frac (3715213969503534371991165290270152924779681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c864dba0a9dc390
  have hBridge2 : q11EdgeS005G014082F04AtanP1 = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e891b38e7d51cf99
  have hBridge3 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge10 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1927489032265432729041 : Int) * (1927489032265432729041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3715213969503534371991165290270152924779681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F04AtanP1 * (q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (3715213969503534371991165290270152924779681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3715213969503534371991165290270152924779681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3715213969503534371991165290270152924779681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F04AtanP1 * (q11EdgeS005G014082F04AtanDown ^ 2)) = q11EdgeS005G014082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F04AtanDown ^ 2) 1 q11EdgeS005G014082F04AtanP1 q11EdgeS005G014082F04AtanP2 q11EdgeS005G014082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b2089bc835f3f055 : q11EdgeS005G014082F04AtanP3 = N3.frac (7161034178737384370144548774147377155613677758931470721495415921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanP3_exact : (q11EdgeS005G014082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G014082F04AtanP3 = N3.frac (7161034178737384370144548774147377155613677758931470721495415921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2089bc835f3f055
  have hBridge2 : q11EdgeS005G014082F04AtanP2 = N3.frac (3715213969503534371991165290270152924779681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c864dba0a9dc390
  have hBridge3 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge10 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3715213969503534371991165290270152924779681 : Int) * (1927489032265432729041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7161034178737384370144548774147377155613677758931470721495415921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F04AtanP2 * (q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (7161034178737384370144548774147377155613677758931470721495415921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7161034178737384370144548774147377155613677758931470721495415921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7161034178737384370144548774147377155613677758931470721495415921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F04AtanP2 * (q11EdgeS005G014082F04AtanDown ^ 2)) = q11EdgeS005G014082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F04AtanDown ^ 2) 2 q11EdgeS005G014082F04AtanP2 q11EdgeS005G014082F04AtanP3 q11EdgeS005G014082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_39082836944172ca : q11EdgeS005G014082F04AtanP4 = N3.frac (13802814839194208826639986125775761083784190575869588475971486011711995980482390461761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanP4_exact : (q11EdgeS005G014082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G014082F04AtanP4 = N3.frac (13802814839194208826639986125775761083784190575869588475971486011711995980482390461761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39082836944172ca
  have hBridge2 : q11EdgeS005G014082F04AtanP3 = N3.frac (7161034178737384370144548774147377155613677758931470721495415921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2089bc835f3f055
  have hBridge3 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge10 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7161034178737384370144548774147377155613677758931470721495415921 : Int) * (1927489032265432729041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13802814839194208826639986125775761083784190575869588475971486011711995980482390461761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F04AtanP3 * (q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (13802814839194208826639986125775761083784190575869588475971486011711995980482390461761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13802814839194208826639986125775761083784190575869588475971486011711995980482390461761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13802814839194208826639986125775761083784190575869588475971486011711995980482390461761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F04AtanP3 * (q11EdgeS005G014082F04AtanDown ^ 2)) = q11EdgeS005G014082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F04AtanDown ^ 2) 3 q11EdgeS005G014082F04AtanP3 q11EdgeS005G014082F04AtanP4 q11EdgeS005G014082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a87bb8bfc873a879 : q11EdgeS005G014082F04AtanP5 = N3.frac (26604774216937400042481093088322853960225497327664037205832933063211011380996765665802406377260570384701201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanP5_exact : (q11EdgeS005G014082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G014082F04AtanP5 = N3.frac (26604774216937400042481093088322853960225497327664037205832933063211011380996765665802406377260570384701201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a87bb8bfc873a879
  have hBridge2 : q11EdgeS005G014082F04AtanP4 = N3.frac (13802814839194208826639986125775761083784190575869588475971486011711995980482390461761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39082836944172ca
  have hBridge3 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge10 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13802814839194208826639986125775761083784190575869588475971486011711995980482390461761 : Int) * (1927489032265432729041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26604774216937400042481093088322853960225497327664037205832933063211011380996765665802406377260570384701201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F04AtanP4 * (q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (26604774216937400042481093088322853960225497327664037205832933063211011380996765665802406377260570384701201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26604774216937400042481093088322853960225497327664037205832933063211011380996765665802406377260570384701201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26604774216937400042481093088322853960225497327664037205832933063211011380996765665802406377260570384701201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F04AtanP4 * (q11EdgeS005G014082F04AtanDown ^ 2)) = q11EdgeS005G014082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F04AtanDown ^ 2) 4 q11EdgeS005G014082F04AtanP4 q11EdgeS005G014082F04AtanP5 q11EdgeS005G014082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_060be80872940c76 : q11EdgeS005G014082F04AtanP6 = N3.frac (51280410509045005038399968853448214154350708322170090118516222884865382804980017557607997488844905714356760927502935016780278241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanP6_exact : (q11EdgeS005G014082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G014082F04AtanP6 = N3.frac (51280410509045005038399968853448214154350708322170090118516222884865382804980017557607997488844905714356760927502935016780278241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_060be80872940c76
  have hBridge2 : q11EdgeS005G014082F04AtanP5 = N3.frac (26604774216937400042481093088322853960225497327664037205832933063211011380996765665802406377260570384701201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a87bb8bfc873a879
  have hBridge3 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43903177929 : Int) * (-43903177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1927489032265432729041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F04AtanDown ^ 2) = (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanDown) := pow_two q11EdgeS005G014082F04AtanDown
  have hBridge10 : (q11EdgeS005G014082F04AtanDown ^ 2) = N3.frac (1927489032265432729041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26604774216937400042481093088322853960225497327664037205832933063211011380996765665802406377260570384701201 : Int) * (1927489032265432729041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (51280410509045005038399968853448214154350708322170090118516222884865382804980017557607997488844905714356760927502935016780278241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F04AtanP5 * (q11EdgeS005G014082F04AtanDown ^ 2)) = N3.frac (51280410509045005038399968853448214154350708322170090118516222884865382804980017557607997488844905714356760927502935016780278241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51280410509045005038399968853448214154350708322170090118516222884865382804980017557607997488844905714356760927502935016780278241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (51280410509045005038399968853448214154350708322170090118516222884865382804980017557607997488844905714356760927502935016780278241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F04AtanP5 * (q11EdgeS005G014082F04AtanDown ^ 2)) = q11EdgeS005G014082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F04AtanDown ^ 2) 5 q11EdgeS005G014082F04AtanP5 q11EdgeS005G014082F04AtanP6 q11EdgeS005G014082F04AtanP5_exact hBridge19
def q11EdgeS005G014082F04AtanSeries : QI := ⟨((-52738036313418435632870829756019576107494965990411013554971146755004626896732751014273540544616675144751802425044237288416090006944151423312366189191091510413 : Rat) / (385 * 2 ^ 520)), ((-52738036312216562307648618910392389908365136291038864437088850474210837479285408148197525509732218067893119595583844076686043219906877198998882479285276713843 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS005G014082F04AtanShifted : QI := ⟨((25844076845074823795769926445660404060967904222412924863547684752898782910040585966068037420712783606229087051357451099978211312473385342828297777224924039222325008509823747 : Rat) / (36716461181640625 * 2 ^ 520)), ((25844076845189443368205797373926688139508502281782821323749999975767603291211260413877490351210196731927736294818588224554427616005317635257055986003849525256512420856861949 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS005G014082F04AtanPositive : QI := ⟨((172116375962165231246947780642016888415443914931310568059906259226562457855666531488760167321438413109838732303453660445618471661428290017795113005266363672551050995657206531 : Rat) / (36716461181640625 * 2 ^ 520)), ((172116375962279850820013779262303179803962052007319777356910278043294568208812739524928126007743726087352411039687534120446233651654777623893145535930372096748004149565199613 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS005G014082F04AtanValue : QI := ⟨((1501631804931 : Rat) / 1099511627776), ((1501631804933 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_53f461eb190d50cf : q11EdgeS005G014082F04AtanSeries.lo = N3.frac (-52738036313418435632870829756019576107494965990411013554971146755004626896732751014273540544616675144751802425044237288416090006944151423312366189191091510413) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_680811c87f4f925f : q11EdgeS005G014082F04AtanSeries.hi = N3.frac (-52738036312216562307648618910392389908365136291038864437088850474210837479285408148197525509732218067893119595583844076686043219906877198998882479285276713843) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanSeries_exact : atser q11EdgeS005G014082F04AtanRatio = q11EdgeS005G014082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082F04AtanRatio q11EdgeS005G014082F04AtanDown q11EdgeS005G014082F04AtanUp q11EdgeS005G014082F04AtanH0 q11EdgeS005G014082F04AtanP6 q11EdgeS005G014082F04AtanSeries
    q11EdgeS005G014082F04AtanDown_exact q11EdgeS005G014082F04AtanUp_exact q11EdgeS005G014082F04AtanH0_exact q11EdgeS005G014082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F04AtanDown = N3.frac (-43903177929) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082F04AtanUp = N3.frac (-5487897241) (137438953472) := by simp only [q11EdgeS005G014082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082F04AtanH0 = N3.frac (993638347846381454219897311618870145579738032909396797984651033585794263016953679475472177818467746512027058587058879944877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ffb39970da10255f
  have hBridge7 : q11EdgeS005G014082F04AtanP6 = N3.frac (51280410509045005038399968853448214154350708322170090118516222884865382804980017557607997488844905714356760927502935016780278241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_060be80872940c76
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-43903177929 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-43903177929 : Int) * (993638347846381454219897311618870145579738032909396797984651033585794263016953679475472177818467746512027058587058879944877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-43623881182577278943421919564112015035333371716029705157983002938490880416020741733562890414053316537265193091610153343019384643019733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanH0) = N3.frac (-43623881182577278943421919564112015035333371716029705157983002938490880416020741733562890414053316537265193091610153343019384643019733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G014082F04AtanDown) = N3.frac (43903177929) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-43903177929) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (43903177929 : Int) * (51280410509045005038399968853448214154350708322170090118516222884865382804980017557607997488844905714356760927502935016780278241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2251372986850764320069575310040995071205755416935414521875182430787266582499734818121207921386143088262633724784276425711429156312750142889 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G014082F04AtanDown) * q11EdgeS005G014082F04AtanP6) = N3.frac (2251372986850764320069575310040995071205755416935414521875182430787266582499734818121207921386143088262633724784276425711429156312750142889) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2251372986850764320069575310040995071205755416935414521875182430787266582499734818121207921386143088262633724784276425711429156312750142889 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (173182537450058793851505793080076543938904262841185732451937110060558967884594986009323686260472545250971824983405878900879165870211549453 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G014082F04AtanDown) * q11EdgeS005G014082F04AtanP6) / (13 : Rat)) = N3.frac (173182537450058793851505793080076543938904262841185732451937110060558967884594986009323686260472545250971824983405878900879165870211549453) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-43623881182577278943421919564112015035333371716029705157983002938490880416020741733562890414053316537265193091610153343019384643019733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (173182537450058793851505793080076543938904262841185732451937110060558967884594986009323686260472545250971824983405878900879165870211549453 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-52738036313418435632870829756019576107494965990411013554971146755004626896732751014273540544616675144751802425044237288416090006944151423312366189191091510413 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanH0) - (((-q11EdgeS005G014082F04AtanDown) * q11EdgeS005G014082F04AtanP6) / (13 : Rat))) = N3.frac (-52738036313418435632870829756019576107494965990411013554971146755004626896732751014273540544616675144751802425044237288416090006944151423312366189191091510413) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-43623881182577278943421919564112015035333371716029705157983002938490880416020741733562890414053316537265193091610153343019384643019733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (173182537450058793851505793080076543938904262841185732451937110060558967884594986009323686260472545250971824983405878900879165870211549453 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-52738036313418435499520275919474304841835505318752074722014864367291612908741176267643135273478535917572564004480377445167784769721624669635408469128198431603 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanH0) + (((-q11EdgeS005G014082F04AtanDown) * q11EdgeS005G014082F04AtanP6) / (13 : Rat))) = N3.frac (-52738036313418435499520275919474304841835505318752074722014864367291612908741176267643135273478535917572564004480377445167784769721624669635408469128198431603) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-5487897241 : Int) * 1099511627776 - (-43903177929 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G014082F04AtanUp - q11EdgeS005G014082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-52738036313418435499520275919474304841835505318752074722014864367291612908741176267643135273478535917572564004480377445167784769721624669635408469128198431603 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-52738036312216562307648618910392389908365136291038864437088850474210837479285408148197525509732218067893119595583844076686043219906877198998882479285276713843 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanH0) + (((-q11EdgeS005G014082F04AtanDown) * q11EdgeS005G014082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G014082F04AtanUp - q11EdgeS005G014082F04AtanDown)) = N3.frac (-52738036312216562307648618910392389908365136291038864437088850474210837479285408148197525509732218067893119595583844076686043219906877198998882479285276713843) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G014082F04AtanSeries.lo = N3.frac (-52738036313418435632870829756019576107494965990411013554971146755004626896732751014273540544616675144751802425044237288416090006944151423312366189191091510413) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53f461eb190d50cf
  have hBridge53 : q11EdgeS005G014082F04AtanSeries.hi = N3.frac (-52738036312216562307648618910392389908365136291038864437088850474210837479285408148197525509732218067893119595583844076686043219906877198998882479285276713843) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_680811c87f4f925f
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-52738036313418435632870829756019576107494965990411013554971146755004626896732751014273540544616675144751802425044237288416090006944151423312366189191091510413 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-52738036313418435632870829756019576107494965990411013554971146755004626896732751014273540544616675144751802425044237288416090006944151423312366189191091510413 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanH0) - (((-q11EdgeS005G014082F04AtanDown) * q11EdgeS005G014082F04AtanP6) / (13 : Rat))) = q11EdgeS005G014082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-52738036312216562307648618910392389908365136291038864437088850474210837479285408148197525509732218067893119595583844076686043219906877198998882479285276713843 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-52738036312216562307648618910392389908365136291038864437088850474210837479285408148197525509732218067893119595583844076686043219906877198998882479285276713843 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G014082F04AtanDown * q11EdgeS005G014082F04AtanH0) + (((-q11EdgeS005G014082F04AtanDown) * q11EdgeS005G014082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G014082F04AtanUp - q11EdgeS005G014082F04AtanDown)) = q11EdgeS005G014082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1c1fc59ac96dd51f : q11EdgeS005G014082F04AtanShifted.lo = N3.frac (25844076845074823795769926445660404060967904222412924863547684752898782910040585966068037420712783606229087051357451099978211312473385342828297777224924039222325008509823747) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_338043306280e0d2 : q11EdgeS005G014082F04AtanShifted.hi = N3.frac (25844076845189443368205797373926688139508502281782821323749999975767603291211260413877490351210196731927736294818588224554427616005317635257055986003849525256512420856861949) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanShifted_exact : atanS q11EdgeS005G014082F04AtanReduced = q11EdgeS005G014082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082F04AtanReduced q11EdgeS005G014082F04AtanRatio q11EdgeS005G014082F04AtanIndex q11EdgeS005G014082F04AtanSeries q11EdgeS005G014082F04AtanShifted
    q11EdgeS005G014082F04AtanIndex_exact q11EdgeS005G014082F04AtanRatio_exact q11EdgeS005G014082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082F04AtanSeries.lo = N3.frac (-52738036313418435632870829756019576107494965990411013554971146755004626896732751014273540544616675144751802425044237288416090006944151423312366189191091510413) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53f461eb190d50cf
  have hBridge9 : q11EdgeS005G014082F04AtanSeries.hi = N3.frac (-52738036312216562307648618910392389908365136291038864437088850474210837479285408148197525509732218067893119595583844076686043219906877198998882479285276713843) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_680811c87f4f925f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-52738036313418435632870829756019576107494965990411013554971146755004626896732751014273540544616675144751802425044237288416090006944151423312366189191091510413 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (25844076845074823795769926445660404060967904222412924863547684752898782910040585966068037420712783606229087051357451099978211312473385342828297777224924039222325008509823747 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G014082F04AtanSeries.lo) = N3.frac (25844076845074823795769926445660404060967904222412924863547684752898782910040585966068037420712783606229087051357451099978211312473385342828297777224924039222325008509823747) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-52738036312216562307648618910392389908365136291038864437088850474210837479285408148197525509732218067893119595583844076686043219906877198998882479285276713843 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (25844076845189443368205797373926688139508502281782821323749999975767603291211260413877490351210196731927736294818588224554427616005317635257055986003849525256512420856861949 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G014082F04AtanSeries.hi) = N3.frac (25844076845189443368205797373926688139508502281782821323749999975767603291211260413877490351210196731927736294818588224554427616005317635257055986003849525256512420856861949) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082F04AtanShifted.lo = N3.frac (25844076845074823795769926445660404060967904222412924863547684752898782910040585966068037420712783606229087051357451099978211312473385342828297777224924039222325008509823747) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c1fc59ac96dd51f
  have hBridge21 : q11EdgeS005G014082F04AtanShifted.hi = N3.frac (25844076845189443368205797373926688139508502281782821323749999975767603291211260413877490351210196731927736294818588224554427616005317635257055986003849525256512420856861949) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_338043306280e0d2
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (25844076845074823795769926445660404060967904222412924863547684752898782910040585966068037420712783606229087051357451099978211312473385342828297777224924039222325008509823747 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (25844076845074823795769926445660404060967904222412924863547684752898782910040585966068037420712783606229087051357451099978211312473385342828297777224924039222325008509823747 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G014082F04AtanSeries.lo) = q11EdgeS005G014082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (25844076845189443368205797373926688139508502281782821323749999975767603291211260413877490351210196731927736294818588224554427616005317635257055986003849525256512420856861949 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (25844076845189443368205797373926688139508502281782821323749999975767603291211260413877490351210196731927736294818588224554427616005317635257055986003849525256512420856861949 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G014082F04AtanSeries.hi) = q11EdgeS005G014082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0ddb4d0e296daa16 : q11EdgeS005G014082F04AtanPositive.lo = N3.frac (172116375962165231246947780642016888415443914931310568059906259226562457855666531488760167321438413109838732303453660445618471661428290017795113005266363672551050995657206531) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77f62b0bebcfd936 : q11EdgeS005G014082F04AtanPositive.hi = N3.frac (172116375962279850820013779262303179803962052007319777356910278043294568208812739524928126007743726087352411039687534120446233651654777623893145535930372096748004149565199613) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F04AtanPositive_exact : atanP q11EdgeS005G014082F04AtanMagnitude = q11EdgeS005G014082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082F04AtanMagnitude q11EdgeS005G014082F04AtanReduced q11EdgeS005G014082F04AtanShifted q11EdgeS005G014082F04AtanPositive
    q11EdgeS005G014082F04AtanReduced_exact q11EdgeS005G014082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F04AtanMagnitude = N3.frac (1190027494432722581749) (247518587368750000000) := by simp only [q11EdgeS005G014082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 247518587368750000000 < (1190027494432722581749 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G014082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G014082F04AtanShifted.lo = N3.frac (25844076845074823795769926445660404060967904222412924863547684752898782910040585966068037420712783606229087051357451099978211312473385342828297777224924039222325008509823747) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c1fc59ac96dd51f
  have hBridge24 : q11EdgeS005G014082F04AtanShifted.hi = N3.frac (25844076845189443368205797373926688139508502281782821323749999975767603291211260413877490351210196731927736294818588224554427616005317635257055986003849525256512420856861949) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_338043306280e0d2
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (25844076845189443368205797373926688139508502281782821323749999975767603291211260413877490351210196731927736294818588224554427616005317635257055986003849525256512420856861949 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (172116375962165231246947780642016888415443914931310568059906259226562457855666531488760167321438413109838732303453660445618471661428290017795113005266363672551050995657206531 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082F04AtanShifted.hi) = N3.frac (172116375962165231246947780642016888415443914931310568059906259226562457855666531488760167321438413109838732303453660445618471661428290017795113005266363672551050995657206531) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (25844076845074823795769926445660404060967904222412924863547684752898782910040585966068037420712783606229087051357451099978211312473385342828297777224924039222325008509823747 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (172116375962279850820013779262303179803962052007319777356910278043294568208812739524928126007743726087352411039687534120446233651654777623893145535930372096748004149565199613 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082F04AtanShifted.lo) = N3.frac (172116375962279850820013779262303179803962052007319777356910278043294568208812739524928126007743726087352411039687534120446233651654777623893145535930372096748004149565199613) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G014082F04AtanPositive.lo = N3.frac (172116375962165231246947780642016888415443914931310568059906259226562457855666531488760167321438413109838732303453660445618471661428290017795113005266363672551050995657206531) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ddb4d0e296daa16
  have hBridge46 : q11EdgeS005G014082F04AtanPositive.hi = N3.frac (172116375962279850820013779262303179803962052007319777356910278043294568208812739524928126007743726087352411039687534120446233651654777623893145535930372096748004149565199613) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77f62b0bebcfd936
  have hInt47 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (172116375962165231246947780642016888415443914931310568059906259226562457855666531488760167321438413109838732303453660445618471661428290017795113005266363672551050995657206531 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (172116375962165231246947780642016888415443914931310568059906259226562457855666531488760167321438413109838732303453660445618471661428290017795113005266363672551050995657206531 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082F04AtanShifted.hi) = q11EdgeS005G014082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (172116375962279850820013779262303179803962052007319777356910278043294568208812739524928126007743726087352411039687534120446233651654777623893145535930372096748004149565199613 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (172116375962279850820013779262303179803962052007319777356910278043294568208812739524928126007743726087352411039687534120446233651654777623893145535930372096748004149565199613 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082F04AtanShifted.lo) = q11EdgeS005G014082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G014082F04AtanValue_exact : atanI q11EdgeS005G014082F04AtanArgument = q11EdgeS005G014082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082F04AtanArgument q11EdgeS005G014082F04AtanMagnitude q11EdgeS005G014082F04AtanPositive q11EdgeS005G014082F04AtanValue
    q11EdgeS005G014082F04AtanMagnitude_exact q11EdgeS005G014082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F04AtanArgument = N3.frac (1190027494432722581749) (247518587368750000000) := by simp only [q11EdgeS005G014082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 247518587368750000000 ≤ (1190027494432722581749 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G014082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082F04AtanPositive.lo = N3.frac (172116375962165231246947780642016888415443914931310568059906259226562457855666531488760167321438413109838732303453660445618471661428290017795113005266363672551050995657206531) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ddb4d0e296daa16
  have hBridge10 : q11EdgeS005G014082F04AtanPositive.hi = N3.frac (172116375962279850820013779262303179803962052007319777356910278043294568208812739524928126007743726087352411039687534120446233651654777623893145535930372096748004149565199613) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77f62b0bebcfd936
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1501631804931 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (172116375962165231246947780642016888415443914931310568059906259226562457855666531488760167321438413109838732303453660445618471661428290017795113005266363672551050995657206531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64519148725828800261335933727294446039054740648183352449073293821508384752617502600510271656536519072062792025700029656712950964800395056415220016496874694640659804828205056 rfl
  have hInt13 : (172116375962165231246947780642016888415443914931310568059906259226562457855666531488760167321438413109838732303453660445618471661428290017795113005266363672551050995657206531 : Int) * 1099511627776 < ((1501631804931 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 61506389678172661734171869600568121321285978124474641946033423850192766408962467762495626898010790978246345313211033077141913412216192576137928295694101305359340195171794943 rfl
  have hBridge14 : (rdn q11EdgeS005G014082F04AtanPositive.lo) = N3.frac (1501631804931) 1099511627776 := root129_rdn_cert (1501631804931 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1501631804933 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (172116375962279850820013779262303179803962052007319777356910278043294568208812739524928126007743726087352411039687534120446233651654777623893145535930372096748004149565199613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64519163678613648335778510127260011620696773991086727252822655465256634360002068752177604325191401604178650726616469231884877279721059045246608330074566567635189131995250687 rfl
  have hInt17 : (172116375962279850820013779262303179803962052007319777356910278043294568208812739524928126007743726087352411039687534120446233651654777623893145535930372096748004149565199613 : Int) * 1099511627776 ≤ (1501631804933 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61506374725387813659729293200602555739643944781571267142284062206444516801577901610828294229355908446130486612294593501969987097295528587306539982116409432364810868004749312 rfl
  have hBridge18 : (rup q11EdgeS005G014082F04AtanPositive.hi) = N3.frac (1501631804933) 1099511627776 := root129_rup_cert (1501631804933 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G014082F04AtanValue.lo = N3.frac (1501631804931) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G014082F04AtanValue.hi = N3.frac (1501631804933) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1501631804931 : Int) * 1099511627776 = (1501631804931 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G014082F04AtanPositive.lo) = q11EdgeS005G014082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1501631804933 : Int) * 1099511627776 = (1501631804933 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G014082F04AtanPositive.hi) = q11EdgeS005G014082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G014082F04 : EV := ⟨⟨((5512212557061 : Rat) / 1099511627776), ((2756106278535 : Rat) / 549755813888)⟩, ⟨((1841722123127 : Rat) / 1099511627776), ((230215265391 : Rat) / 137438953472)⟩, ⟨((1501631804931 : Rat) / 1099511627776), ((1501631804933 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G014082F04AtU_exact : edge q11EdgeS005G014082F04U q11EdgeS005G014082Y = q11EdgeS005G014082F04 := by
  refine q11Edge082_exact q11EdgeS005G014082F04U q11EdgeS005G014082Y q11EdgeS005G014082F04LogArgument q11EdgeS005G014082F04AtanArgument q11EdgeS005G014082F04LogValue q11EdgeS005G014082F04AtanValue q11EdgeS005G014082F04
    q11EdgeS005G014082F04LogArgument_exact q11EdgeS005G014082F04AtanArgument_exact q11EdgeS005G014082F04LogValue_exact q11EdgeS005G014082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F04U = N3.frac (1190027494432722581749) (227664057987200005000) := by simp only [q11EdgeS005G014082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 227664057987200005000 ≤ (1190027494432722581749 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G014082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082F04LogValue.lo = N3.frac (1841722123127) (549755813888) := by simp only [q11EdgeS005G014082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082F04LogValue.hi = N3.frac (230215265391) (68719476736) := by simp only [q11EdgeS005G014082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1841722123127 : Int) * (1099511627776 : Int) = (1841722123127 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.lo) = N3.frac (1841722123127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (230215265391 : Int) * (137438953472 : Int) = (230215265391 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.hi) = N3.frac (230215265391) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082F04AtanValue.lo = N3.frac (1501631804931) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082F04AtanValue.hi = N3.frac (1501631804933) (1099511627776) := by simp only [q11EdgeS005G014082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1841722123127 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (742210495351 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.lo) - (1 : Rat)) = N3.frac (742210495351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (14724663469623290098236784640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1190027494432722581749 : Int) * (742210495351 : Int) * (14724663469623290098236784640000 : Int) = (51955935066130613067264051879347 : Int) * 227664057987200005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.lo) - (1 : Rat))) = N3.frac (51955935066130613067264051879347) (14724663469623290098236784640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (184058293370291126227959808 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (1501631804931 : Int) * (184058293370291126227959808 : Int) = (273295428753314323945078125 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082F04AtanValue.lo) = N3.frac (273295428753314323945078125) (184058293370291126227959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14724663469623290098236784640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (184058293370291126227959808 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (14724663469623290098236784640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((51955935066130613067264051879347 : Int) * 184058293370291126227959808 + (273295428753314323945078125 : Int) * 14724663469623290098236784640000) * (14724663469623290098236784640000 : Int) = (73819569366395758982870301879347 : Int) * 14724663469623290098236784640000 * 184058293370291126227959808 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F04AtanValue.lo)) = N3.frac (73819569366395758982870301879347) (14724663469623290098236784640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((230215265391 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (92776311919 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.hi) - (1 : Rat)) = N3.frac (92776311919) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (31289909872949491458753167360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1190027494432722581749 : Int) * (92776311919 : Int) * (31289909872949491458753167360000 : Int) = (110406362015676306204740200566331 : Int) * 227664057987200005000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.hi) - (1 : Rat))) = N3.frac (110406362015676306204740200566331) (31289909872949491458753167360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (1501631804933 : Int) * (3128990987294949145875316736 : Int) = (4646022288812531471750546875 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082F04AtanValue.hi) = N3.frac (4646022288812531471750546875) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (31289909872949491458753167360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (31289909872949491458753167360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((110406362015676306204740200566331 : Int) * 3128990987294949145875316736 + (4646022288812531471750546875 : Int) * 31289909872949491458753167360000) * (31289909872949491458753167360000 : Int) = (156866584903801620922245669316331 : Int) * 31289909872949491458753167360000 * 3128990987294949145875316736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F04AtanValue.hi)) = N3.frac (156866584903801620922245669316331) (31289909872949491458753167360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14724663469623290098236784640000 : Nat) := by decide +kernel
  have hInt79 : (5512212557061 : Int) * 14724663469623290098236784640000 ≤ (73819569366395758982870301879347 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (73819569366395758982870301879347 : Int) * 1099511627776 < ((5512212557061 : Int)+1) * 14724663469623290098236784640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F04AtanValue.lo))) = N3.frac (5512212557061) 1099511627776 := root129_rdn_cert (5512212557061 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (31289909872949491458753167360000 : Nat) := by decide +kernel
  have hInt83 : ((5512212557070 : Int)-1) * 31289909872949491458753167360000 < (156866584903801620922245669316331 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (156866584903801620922245669316331 : Int) * 1099511627776 ≤ (5512212557070 : Int) * 31289909872949491458753167360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F04AtanValue.hi))) = N3.frac (5512212557070) 1099511627776 := root129_rup_cert (5512212557070 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082F04.g.lo = N3.frac (5512212557061) (1099511627776) := by simp only [q11EdgeS005G014082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5512212557061 : Int) * 1099511627776 = (5512212557061 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F04AtanValue.lo))) = q11EdgeS005G014082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082F04.g.hi = N3.frac (2756106278535) (549755813888) := by simp only [q11EdgeS005G014082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5512212557070 : Int) * 549755813888 = (2756106278535 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F04AtanValue.hi))) = q11EdgeS005G014082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082F04.l.lo = N3.frac (1841722123127) (1099511627776) := by simp only [q11EdgeS005G014082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1841722123127 : Int) * 1099511627776 = (1841722123127 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.lo) = q11EdgeS005G014082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082F04.l.hi = N3.frac (230215265391) (137438953472) := by simp only [q11EdgeS005G014082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (230215265391 : Int) * 137438953472 = (230215265391 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F04LogValue.hi) = q11EdgeS005G014082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082F04.a.lo = N3.frac (1501631804931) (1099511627776) := by simp only [q11EdgeS005G014082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1501631804931 : Int) * 1099511627776 = (1501631804931 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082F04AtanValue.lo = q11EdgeS005G014082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082F04.a.hi = N3.frac (1501631804933) (1099511627776) := by simp only [q11EdgeS005G014082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1501631804933 : Int) * 1099511627776 = (1501631804933 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082F04AtanValue.hi = q11EdgeS005G014082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082F04_exact : edge (q11EdgeS005G014082X + frequencyEdge 4) q11EdgeS005G014082Y = q11EdgeS005G014082F04 := by
  rw [q11EdgeS005G014082F04U_exact]
  exact q11EdgeS005G014082F04AtU_exact

end Li2Lean.P0.Q11Data
end
