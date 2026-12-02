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

def q11EdgeS005G014082P08U : Rat := ((-119040838993677447001 : Rat) / 227664057987200005000)
def q11EdgeS005G014082P08LogArgument : Rat := ((75436172441340164021270684854425163894001 : Rat) / 51830923299199166392004419872000025000000)
def q11EdgeS005G014082P08AtanArgument : Rat := ((-119040838993677447001 : Rat) / 247518587368750000000)
theorem q11EdgeS005G014082P08U_exact : q11EdgeS005G014082X - pinnedEdge 8 = q11EdgeS005G014082P08U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 32 - (40 : Int) * 227664057987200005000) * (227664057987200005000 : Int) = (-119040838993677447001 : Int) * 227664057987200005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X - pinnedEdge 8) = N3.frac (-119040838993677447001) (227664057987200005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082P08U = N3.frac (-119040838993677447001) (227664057987200005000) := by simp only [q11EdgeS005G014082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-119040838993677447001 : Int) * 227664057987200005000 = (-119040838993677447001 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X - pinnedEdge 8) = q11EdgeS005G014082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082P08LogArgument_exact : q11EdgeS005G014082P08U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082P08LogArgument := by
  have hBridge1 : q11EdgeS005G014082P08U = N3.frac (-119040838993677447001) (227664057987200005000) := by simp only [q11EdgeS005G014082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119040838993677447001 : Int) * (-119040838993677447001 : Int) * (51830923299199166392004419872000025000000 : Int) = (14170721348318636972794122354425163894001 : Int) * 227664057987200005000 * 227664057987200005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P08U * q11EdgeS005G014082P08U) = N3.frac (14170721348318636972794122354425163894001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08U ^ 2) = (q11EdgeS005G014082P08U * q11EdgeS005G014082P08U) := pow_two q11EdgeS005G014082P08U
  have hBridge8 : (q11EdgeS005G014082P08U ^ 2) = N3.frac (14170721348318636972794122354425163894001) (51830923299199166392004419872000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14170721348318636972794122354425163894001 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 51830923299199166392004419872000025000000) * (51830923299199166392004419872000025000000 : Int) = (75436172441340164021270684854425163894001 : Int) * 51830923299199166392004419872000025000000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082P08U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (75436172441340164021270684854425163894001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082P08LogArgument = N3.frac (75436172441340164021270684854425163894001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (75436172441340164021270684854425163894001 : Int) * 51830923299199166392004419872000025000000 = (75436172441340164021270684854425163894001 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082P08U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082P08AtanArgument_exact : q11EdgeS005G014082P08U / q11EdgeS005G014082Y = q11EdgeS005G014082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G014082P08U = N3.frac (-119040838993677447001) (227664057987200005000) := by simp only [q11EdgeS005G014082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119040838993677447001 : Int) * 45532811597440001 * (247518587368750000000 : Int) = (-119040838993677447001 : Int) * 227664057987200005000 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P08U / q11EdgeS005G014082Y) = N3.frac (-119040838993677447001) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082P08AtanArgument = N3.frac (-119040838993677447001) (247518587368750000000) := by simp only [q11EdgeS005G014082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-119040838993677447001 : Int) * 247518587368750000000 = (-119040838993677447001 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P08U / q11EdgeS005G014082Y) = q11EdgeS005G014082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082P08LogK : Int := 1
def q11EdgeS005G014082P08LogDown : Rat := ((400064977983 : Rat) / 549755813888)
def q11EdgeS005G014082P08LogUp : Rat := ((800129955967 : Rat) / 1099511627776)
def q11EdgeS005G014082P08LogY : Rat := ((-149690835905 : Rat) / 949820791871)
theorem q11EdgeS005G014082P08LogK_exact : logRed q11EdgeS005G014082P08LogArgument = q11EdgeS005G014082P08LogK := by
  have hBridge1 : q11EdgeS005G014082P08LogArgument = N3.frac (75436172441340164021270684854425163894001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830923299199166392004419872000025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-14104078378504494987189114667210402893999 : Int) * 75436172441340164021270684854425163894001 + (20527469336118917621060975736592529867779 : Int) * 51830923299199166392004419872000025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082P08LogArgument.num = (75436172441340164021270684854425163894001 : Int) ∧ q11EdgeS005G014082P08LogArgument.den = (51830923299199166392004419872000025000000 : Nat) := N3.canonical hInt2 (-14104078378504494987189114667210402893999) (20527469336118917621060975736592529867779) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 75436172441340164021270684854425163894001 := by decide +kernel
  have hInt6 : (75436172441340164021270684854425163894001 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 75436172441340164021270684854425163894001 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 51830923299199166392004419872000025000000 := by decide +kernel
  have hInt9 : (51830923299199166392004419872000025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 51830923299199166392004419872000025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (75436172441340164021270684854425163894001 : Int) * 1 * (51830923299199166392004419872000025000000 : Int) = (75436172441340164021270684854425163894001 : Int) * 51830923299199166392004419872000025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P08LogArgument / pow2z (0 : Int)) = N3.frac (75436172441340164021270684854425163894001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 51830923299199166392004419872000025000000 < (75436172441340164021270684854425163894001 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G014082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75436172441340164021270684854425163894001 : Int) - (Nat.log2 51830923299199166392004419872000025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G014082P08LogArgument (0) he hBridge42
theorem q11EdgeS005G014082P08LogDown_exact : rdn (q11EdgeS005G014082P08LogArgument / pow2z q11EdgeS005G014082P08LogK) = q11EdgeS005G014082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G014082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P08LogArgument = N3.frac (75436172441340164021270684854425163894001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (103661846598398332784008839744000050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75436172441340164021270684854425163894001 : Int) * 1 * (103661846598398332784008839744000050000000 : Int) = (75436172441340164021270684854425163894001 : Int) * 51830923299199166392004419872000025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P08LogArgument / pow2z q11EdgeS005G014082P08LogK) = N3.frac (75436172441340164021270684854425163894001) (103661846598398332784008839744000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103661846598398332784008839744000050000000 : Nat) := by decide +kernel
  have hInt17 : (800129955966 : Int) * 103661846598398332784008839744000050000000 ≤ (75436172441340164021270684854425163894001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (75436172441340164021270684854425163894001 : Int) * 1099511627776 < ((800129955966 : Int)+1) * 103661846598398332784008839744000050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082P08LogArgument / pow2z q11EdgeS005G014082P08LogK)) = N3.frac (800129955966) 1099511627776 := root129_rdn_cert (800129955966 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P08LogDown = N3.frac (400064977983) (549755813888) := by simp only [q11EdgeS005G014082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (800129955966 : Int) * 549755813888 = (400064977983 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082P08LogArgument / pow2z q11EdgeS005G014082P08LogK)) = q11EdgeS005G014082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P08LogUp_exact : rup (q11EdgeS005G014082P08LogArgument / pow2z q11EdgeS005G014082P08LogK) = q11EdgeS005G014082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G014082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P08LogArgument = N3.frac (75436172441340164021270684854425163894001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (103661846598398332784008839744000050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75436172441340164021270684854425163894001 : Int) * 1 * (103661846598398332784008839744000050000000 : Int) = (75436172441340164021270684854425163894001 : Int) * 51830923299199166392004419872000025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P08LogArgument / pow2z q11EdgeS005G014082P08LogK) = N3.frac (75436172441340164021270684854425163894001) (103661846598398332784008839744000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103661846598398332784008839744000050000000 : Nat) := by decide +kernel
  have hInt17 : ((800129955967 : Int)-1) * 103661846598398332784008839744000050000000 < (75436172441340164021270684854425163894001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (75436172441340164021270684854425163894001 : Int) * 1099511627776 ≤ (800129955967 : Int) * 103661846598398332784008839744000050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082P08LogArgument / pow2z q11EdgeS005G014082P08LogK)) = N3.frac (800129955967) 1099511627776 := root129_rup_cert (800129955967 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P08LogUp = N3.frac (800129955967) (1099511627776) := by simp only [q11EdgeS005G014082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (800129955967 : Int) * 1099511627776 = (800129955967 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082P08LogArgument / pow2z q11EdgeS005G014082P08LogK)) = q11EdgeS005G014082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P08LogY_exact : logCoordinate q11EdgeS005G014082P08LogDown = q11EdgeS005G014082P08LogY := by
  have hBridge1 : q11EdgeS005G014082P08LogDown = N3.frac (400064977983) (549755813888) := by simp only [q11EdgeS005G014082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((400064977983 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-149690835905 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082P08LogDown - (1 : Rat)) = N3.frac (-149690835905) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((400064977983 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (949820791871 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P08LogDown + (1 : Rat)) = N3.frac (949820791871) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-149690835905 : Int) * 549755813888 * (949820791871 : Int) = (-149690835905 : Int) * 549755813888 * (949820791871 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082P08LogDown - (1 : Rat)) / (q11EdgeS005G014082P08LogDown + (1 : Rat))) = N3.frac (-149690835905) (949820791871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082P08LogDown = ((q11EdgeS005G014082P08LogDown - (1 : Rat)) / (q11EdgeS005G014082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082P08LogDown = N3.frac (-149690835905) (949820791871) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-149690835905 : Int) * 949820791871 = (-149690835905 : Int) * 949820791871 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082P08LogDown = q11EdgeS005G014082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082P08LogH0 : Rat := ((59660488488184124715111881887400532672992443902530356803521214427047782883435918915691070476780349486427850384825396258724 : Rat) / 59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899)
def q11EdgeS005G014082P08LogH1 : Rat := ((22191516303084375460491415055621299563270756664261790863053194103682667625120289757459443214516033 : Rat) / 65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939)
def q11EdgeS005G014082P08LogH2 : Rat := ((74006814103516111503171656460468437490204311341322591621543674793404249504 : Rat) / 363458836568875436909662952915651499781121632522517118124542450151219286895)
def q11EdgeS005G014082P08LogH3 : Rat := ((11737639691635607619436188502934666957234989696217 : Rat) / 80575291130939285948431001711197956867410026917219)
def q11EdgeS005G014082P08LogH4 : Rat := ((10125421020560427231008276 : Rat) / 89313794130374896468383459)
def q11EdgeS005G014082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P08LogP1 : Rat := ((22407346353937637169025 : Rat) / 902159536670453499680641)
def q11EdgeS005G014082P08LogP2 : Rat := ((502089170625322322209458320092387216419450625 : Rat) / 813891829605447332812434360719171281488990170881)
def q11EdgeS005G014082P08LogP3 : Rat := ((11250485946762888334552834202002274699230356906414954305970766890625 : Rat) / 734260275896718054362955460435659595517417439439428521463722121517614721)
def q11EdgeS005G014082P08LogP4 : Rat := ((252093535259224031872266994822991651829959117569442223868626984228634407162358826812890625 : Rat) / 662419910298502515498334304386034796215841404816947955497233564154508078736906724340229580316161)
def q11EdgeS005G014082P08LogP5 : Rat := ((5648747158142022788912960449052190665616254432611790766926187351809359390505658225736606673395699654001962890625 : Rat) / 597608439356180397994577380959430930332587872749523871287277602401286041906762704858676571301604859409225870473311139201)
def q11EdgeS005G014082P08LogP6 : Rat := ((126573434038309243889090013379186230210438110058286849319300804309296480999800553120736129123732469044536911639275004137183730712890625 : Rat) / 539138152759924516192120521404962413294829388402854300803842056870226281360998540549672021224191637956170887899012668578512715833811481395907841)
theorem q11EdgeS005G014082P08LogH6_exact : hsum (q11EdgeS005G014082P08LogY ^ 2) 6 0 = q11EdgeS005G014082P08LogH6 := by
  have hBridge1 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge8 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082P08LogH5_exact : hsum (q11EdgeS005G014082P08LogY ^ 2) 5 1 = q11EdgeS005G014082P08LogH5 := by
  have hBridge1 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge8 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22407346353937637169025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 902159536670453499680641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH6)) = q11EdgeS005G014082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P08LogY ^ 2) 5 0 q11EdgeS005G014082P08LogH6 q11EdgeS005G014082P08LogH5 q11EdgeS005G014082P08LogH6_exact hBridge32
theorem q11EdgeS005G014082P08LogH4_exact : hsum (q11EdgeS005G014082P08LogY ^ 2) 4 2 = q11EdgeS005G014082P08LogH4 := by
  have hBridge1 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge8 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P08LogH4 = N3.frac (10125421020560427231008276) (89313794130374896468383459) := by simp only [q11EdgeS005G014082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9923754903374988496487051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22407346353937637169025 : Int) * (1 : Int) * (9923754903374988496487051 : Int) = (22407346353937637169025 : Int) * 902159536670453499680641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH5) = N3.frac (22407346353937637169025) (9923754903374988496487051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9923754903374988496487051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (89313794130374896468383459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9923754903374988496487051 + (22407346353937637169025 : Int) * 9) * (89313794130374896468383459 : Int) = (10125421020560427231008276 : Int) * 9 * 9923754903374988496487051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH5)) = N3.frac (10125421020560427231008276) (89313794130374896468383459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89313794130374896468383459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (89313794130374896468383459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10125421020560427231008276 : Int) * 89313794130374896468383459 = (10125421020560427231008276 : Int) * 89313794130374896468383459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH5)) = q11EdgeS005G014082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P08LogY ^ 2) 4 1 q11EdgeS005G014082P08LogH5 q11EdgeS005G014082P08LogH4 q11EdgeS005G014082P08LogH5_exact hBridge32
theorem q11EdgeS005G014082P08LogH3_exact : hsum (q11EdgeS005G014082P08LogY ^ 2) 3 3 = q11EdgeS005G014082P08LogH3 := by
  have hBridge1 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge8 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P08LogH3 = N3.frac (11737639691635607619436188502934666957234989696217) (80575291130939285948431001711197956867410026917219) := by simp only [q11EdgeS005G014082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P08LogH4 = N3.frac (10125421020560427231008276) (89313794130374896468383459) := by simp only [q11EdgeS005G014082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (89313794130374896468383459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (80575291130939285948431001711197956867410026917219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22407346353937637169025 : Int) * (10125421020560427231008276 : Int) * (80575291130939285948431001711197956867410026917219 : Int) = (226883815787138198231759687049244547604985850900 : Int) * 902159536670453499680641 * 89313794130374896468383459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH4) = N3.frac (226883815787138198231759687049244547604985850900) (80575291130939285948431001711197956867410026917219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (80575291130939285948431001711197956867410026917219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (80575291130939285948431001711197956867410026917219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 80575291130939285948431001711197956867410026917219 + (226883815787138198231759687049244547604985850900 : Int) * 7) * (80575291130939285948431001711197956867410026917219 : Int) = (11737639691635607619436188502934666957234989696217 : Int) * 7 * 80575291130939285948431001711197956867410026917219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH4)) = N3.frac (11737639691635607619436188502934666957234989696217) (80575291130939285948431001711197956867410026917219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80575291130939285948431001711197956867410026917219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (80575291130939285948431001711197956867410026917219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11737639691635607619436188502934666957234989696217 : Int) * 80575291130939285948431001711197956867410026917219 = (11737639691635607619436188502934666957234989696217 : Int) * 80575291130939285948431001711197956867410026917219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH4)) = q11EdgeS005G014082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P08LogY ^ 2) 3 2 q11EdgeS005G014082P08LogH4 q11EdgeS005G014082P08LogH3 q11EdgeS005G014082P08LogH4_exact hBridge32
theorem q11EdgeS005G014082P08LogH2_exact : hsum (q11EdgeS005G014082P08LogY ^ 2) 2 4 = q11EdgeS005G014082P08LogH2 := by
  have hBridge1 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge8 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P08LogH2 = N3.frac (74006814103516111503171656460468437490204311341322591621543674793404249504) (363458836568875436909662952915651499781121632522517118124542450151219286895) := by simp only [q11EdgeS005G014082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P08LogH3 = N3.frac (11737639691635607619436188502934666957234989696217) (80575291130939285948431001711197956867410026917219) := by simp only [q11EdgeS005G014082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (80575291130939285948431001711197956867410026917219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (72691767313775087381932590583130299956224326504503423624908490030243857379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22407346353937637169025 : Int) * (11737639691635607619436188502934666957234989696217 : Int) * (72691767313775087381932590583130299956224326504503423624908490030243857379 : Int) = (263009357948204824247813175467627506795996967363833599327036952632078425 : Int) * 902159536670453499680641 * 80575291130939285948431001711197956867410026917219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH3) = N3.frac (263009357948204824247813175467627506795996967363833599327036952632078425) (72691767313775087381932590583130299956224326504503423624908490030243857379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72691767313775087381932590583130299956224326504503423624908490030243857379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (363458836568875436909662952915651499781121632522517118124542450151219286895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 72691767313775087381932590583130299956224326504503423624908490030243857379 + (263009357948204824247813175467627506795996967363833599327036952632078425 : Int) * 5) * (363458836568875436909662952915651499781121632522517118124542450151219286895 : Int) = (74006814103516111503171656460468437490204311341322591621543674793404249504 : Int) * 5 * 72691767313775087381932590583130299956224326504503423624908490030243857379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH3)) = N3.frac (74006814103516111503171656460468437490204311341322591621543674793404249504) (363458836568875436909662952915651499781121632522517118124542450151219286895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363458836568875436909662952915651499781121632522517118124542450151219286895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (363458836568875436909662952915651499781121632522517118124542450151219286895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (74006814103516111503171656460468437490204311341322591621543674793404249504 : Int) * 363458836568875436909662952915651499781121632522517118124542450151219286895 = (74006814103516111503171656460468437490204311341322591621543674793404249504 : Int) * 363458836568875436909662952915651499781121632522517118124542450151219286895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH3)) = q11EdgeS005G014082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P08LogY ^ 2) 2 3 q11EdgeS005G014082P08LogH3 q11EdgeS005G014082P08LogH2 q11EdgeS005G014082P08LogH3_exact hBridge32
theorem q11EdgeS005G014082P08LogH1_exact : hsum (q11EdgeS005G014082P08LogY ^ 2) 1 5 = q11EdgeS005G014082P08LogH1 := by
  have hBridge1 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge8 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P08LogH1 = N3.frac (22191516303084375460491415055621299563270756664261790863053194103682667625120289757459443214516033) (65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939) := by simp only [q11EdgeS005G014082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P08LogH2 = N3.frac (74006814103516111503171656460468437490204311341322591621543674793404249504) (363458836568875436909662952915651499781121632522517118124542450151219286895) := by simp only [q11EdgeS005G014082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (363458836568875436909662952915651499781121632522517118124542450151219286895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22407346353937637169025 : Int) * (74006814103516111503171656460468437490204311341322591621543674793404249504 : Int) * (65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 : Int) = (331659263233792449046383010882151288147990305302508331644486486583901026802367854231867064082720 : Int) * 902159536670453499680641 * 363458836568875436909662952915651499781121632522517118124542450151219286895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH2) = N3.frac (331659263233792449046383010882151288147990305302508331644486486583901026802367854231867064082720) (65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 + (331659263233792449046383010882151288147990305302508331644486486583901026802367854231867064082720 : Int) * 3) * (65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 : Int) = (22191516303084375460491415055621299563270756664261790863053194103682667625120289757459443214516033 : Int) * 3 * 65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH2)) = N3.frac (22191516303084375460491415055621299563270756664261790863053194103682667625120289757459443214516033) (65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22191516303084375460491415055621299563270756664261790863053194103682667625120289757459443214516033 : Int) * 65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 = (22191516303084375460491415055621299563270756664261790863053194103682667625120289757459443214516033 : Int) * 65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH2)) = q11EdgeS005G014082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P08LogY ^ 2) 1 4 q11EdgeS005G014082P08LogH2 q11EdgeS005G014082P08LogH1 q11EdgeS005G014082P08LogH2_exact hBridge32
theorem q11EdgeS005G014082P08LogH0_exact : hsum (q11EdgeS005G014082P08LogY ^ 2) 0 6 = q11EdgeS005G014082P08LogH0 := by
  have hBridge1 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge8 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P08LogH0 = N3.frac (59660488488184124715111881887400532672992443902530356803521214427047782883435918915691070476780349486427850384825396258724) (59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899) := by simp only [q11EdgeS005G014082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P08LogH1 = N3.frac (22191516303084375460491415055621299563270756664261790863053194103682667625120289757459443214516033) (65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939) := by simp only [q11EdgeS005G014082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22407346353937637169025 : Int) * (22191516303084375460491415055621299563270756664261790863053194103682667625120289757459443214516033 : Int) * (59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 : Int) = (497252991922265313648721172416870570066244500327493546080731789320464734666411134682089917921468404914489207967593477825 : Int) * 902159536670453499680641 * 65579571119551749034335096134217444825368299076877847594226122851296299794953765709682728451299939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH1) = N3.frac (497252991922265313648721172416870570066244500327493546080731789320464734666411134682089917921468404914489207967593477825) (59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 + (497252991922265313648721172416870570066244500327493546080731789320464734666411134682089917921468404914489207967593477825 : Int) * 1) * (59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 : Int) = (59660488488184124715111881887400532672992443902530356803521214427047782883435918915691070476780349486427850384825396258724 : Int) * 1 * 59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH1)) = N3.frac (59660488488184124715111881887400532672992443902530356803521214427047782883435918915691070476780349486427850384825396258724) (59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59660488488184124715111881887400532672992443902530356803521214427047782883435918915691070476780349486427850384825396258724 : Int) * 59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 = (59660488488184124715111881887400532672992443902530356803521214427047782883435918915691070476780349486427850384825396258724 : Int) * 59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P08LogY ^ 2) * q11EdgeS005G014082P08LogH1)) = q11EdgeS005G014082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P08LogY ^ 2) 0 5 q11EdgeS005G014082P08LogH1 q11EdgeS005G014082P08LogH0 q11EdgeS005G014082P08LogH1_exact hBridge32
theorem q11EdgeS005G014082P08LogP0_exact : (q11EdgeS005G014082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P08LogP0 := by
  have hBridge1 : q11EdgeS005G014082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082P08LogP1_exact : (q11EdgeS005G014082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P08LogP1 := by
  have hBridge1 : q11EdgeS005G014082P08LogP1 = N3.frac (22407346353937637169025) (902159536670453499680641) := by simp only [q11EdgeS005G014082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge10 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (22407346353937637169025 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 1 * 902159536670453499680641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P08LogP0 * (q11EdgeS005G014082P08LogY ^ 2)) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22407346353937637169025 : Int) * 902159536670453499680641 = (22407346353937637169025 : Int) * 902159536670453499680641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P08LogP0 * (q11EdgeS005G014082P08LogY ^ 2)) = q11EdgeS005G014082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P08LogY ^ 2) 0 q11EdgeS005G014082P08LogP0 q11EdgeS005G014082P08LogP1 q11EdgeS005G014082P08LogP0_exact hBridge19
theorem q11EdgeS005G014082P08LogP2_exact : (q11EdgeS005G014082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P08LogP2 := by
  have hBridge1 : q11EdgeS005G014082P08LogP2 = N3.frac (502089170625322322209458320092387216419450625) (813891829605447332812434360719171281488990170881) := by simp only [q11EdgeS005G014082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P08LogP1 = N3.frac (22407346353937637169025) (902159536670453499680641) := by simp only [q11EdgeS005G014082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge10 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge9.trans hBridge8
  have hInt11 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (813891829605447332812434360719171281488990170881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22407346353937637169025 : Int) * (22407346353937637169025 : Int) * (813891829605447332812434360719171281488990170881 : Int) = (502089170625322322209458320092387216419450625 : Int) * 902159536670453499680641 * 902159536670453499680641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P08LogP1 * (q11EdgeS005G014082P08LogY ^ 2)) = N3.frac (502089170625322322209458320092387216419450625) (813891829605447332812434360719171281488990170881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (813891829605447332812434360719171281488990170881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (813891829605447332812434360719171281488990170881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (502089170625322322209458320092387216419450625 : Int) * 813891829605447332812434360719171281488990170881 = (502089170625322322209458320092387216419450625 : Int) * 813891829605447332812434360719171281488990170881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P08LogP1 * (q11EdgeS005G014082P08LogY ^ 2)) = q11EdgeS005G014082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P08LogY ^ 2) 1 q11EdgeS005G014082P08LogP1 q11EdgeS005G014082P08LogP2 q11EdgeS005G014082P08LogP1_exact hBridge19
theorem q11EdgeS005G014082P08LogP3_exact : (q11EdgeS005G014082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P08LogP3 := by
  have hBridge1 : q11EdgeS005G014082P08LogP3 = N3.frac (11250485946762888334552834202002274699230356906414954305970766890625) (734260275896718054362955460435659595517417439439428521463722121517614721) := by simp only [q11EdgeS005G014082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P08LogP2 = N3.frac (502089170625322322209458320092387216419450625) (813891829605447332812434360719171281488990170881) := by simp only [q11EdgeS005G014082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge10 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge9.trans hBridge8
  have hInt11 : (813891829605447332812434360719171281488990170881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (734260275896718054362955460435659595517417439439428521463722121517614721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (502089170625322322209458320092387216419450625 : Int) * (22407346353937637169025 : Int) * (734260275896718054362955460435659595517417439439428521463722121517614721 : Int) = (11250485946762888334552834202002274699230356906414954305970766890625 : Int) * 813891829605447332812434360719171281488990170881 * 902159536670453499680641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P08LogP2 * (q11EdgeS005G014082P08LogY ^ 2)) = N3.frac (11250485946762888334552834202002274699230356906414954305970766890625) (734260275896718054362955460435659595517417439439428521463722121517614721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (734260275896718054362955460435659595517417439439428521463722121517614721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (734260275896718054362955460435659595517417439439428521463722121517614721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11250485946762888334552834202002274699230356906414954305970766890625 : Int) * 734260275896718054362955460435659595517417439439428521463722121517614721 = (11250485946762888334552834202002274699230356906414954305970766890625 : Int) * 734260275896718054362955460435659595517417439439428521463722121517614721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P08LogP2 * (q11EdgeS005G014082P08LogY ^ 2)) = q11EdgeS005G014082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P08LogY ^ 2) 2 q11EdgeS005G014082P08LogP2 q11EdgeS005G014082P08LogP3 q11EdgeS005G014082P08LogP2_exact hBridge19
theorem q11EdgeS005G014082P08LogP4_exact : (q11EdgeS005G014082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P08LogP4 := by
  have hBridge1 : q11EdgeS005G014082P08LogP4 = N3.frac (252093535259224031872266994822991651829959117569442223868626984228634407162358826812890625) (662419910298502515498334304386034796215841404816947955497233564154508078736906724340229580316161) := by simp only [q11EdgeS005G014082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P08LogP3 = N3.frac (11250485946762888334552834202002274699230356906414954305970766890625) (734260275896718054362955460435659595517417439439428521463722121517614721) := by simp only [q11EdgeS005G014082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge10 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge9.trans hBridge8
  have hInt11 : (734260275896718054362955460435659595517417439439428521463722121517614721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (662419910298502515498334304386034796215841404816947955497233564154508078736906724340229580316161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11250485946762888334552834202002274699230356906414954305970766890625 : Int) * (22407346353937637169025 : Int) * (662419910298502515498334304386034796215841404816947955497233564154508078736906724340229580316161 : Int) = (252093535259224031872266994822991651829959117569442223868626984228634407162358826812890625 : Int) * 734260275896718054362955460435659595517417439439428521463722121517614721 * 902159536670453499680641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P08LogP3 * (q11EdgeS005G014082P08LogY ^ 2)) = N3.frac (252093535259224031872266994822991651829959117569442223868626984228634407162358826812890625) (662419910298502515498334304386034796215841404816947955497233564154508078736906724340229580316161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (662419910298502515498334304386034796215841404816947955497233564154508078736906724340229580316161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (662419910298502515498334304386034796215841404816947955497233564154508078736906724340229580316161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (252093535259224031872266994822991651829959117569442223868626984228634407162358826812890625 : Int) * 662419910298502515498334304386034796215841404816947955497233564154508078736906724340229580316161 = (252093535259224031872266994822991651829959117569442223868626984228634407162358826812890625 : Int) * 662419910298502515498334304386034796215841404816947955497233564154508078736906724340229580316161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P08LogP3 * (q11EdgeS005G014082P08LogY ^ 2)) = q11EdgeS005G014082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P08LogY ^ 2) 3 q11EdgeS005G014082P08LogP3 q11EdgeS005G014082P08LogP4 q11EdgeS005G014082P08LogP3_exact hBridge19
theorem q11EdgeS005G014082P08LogP5_exact : (q11EdgeS005G014082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P08LogP5 := by
  have hBridge1 : q11EdgeS005G014082P08LogP5 = N3.frac (5648747158142022788912960449052190665616254432611790766926187351809359390505658225736606673395699654001962890625) (597608439356180397994577380959430930332587872749523871287277602401286041906762704858676571301604859409225870473311139201) := by simp only [q11EdgeS005G014082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P08LogP4 = N3.frac (252093535259224031872266994822991651829959117569442223868626984228634407162358826812890625) (662419910298502515498334304386034796215841404816947955497233564154508078736906724340229580316161) := by simp only [q11EdgeS005G014082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge10 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge9.trans hBridge8
  have hInt11 : (662419910298502515498334304386034796215841404816947955497233564154508078736906724340229580316161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (597608439356180397994577380959430930332587872749523871287277602401286041906762704858676571301604859409225870473311139201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (252093535259224031872266994822991651829959117569442223868626984228634407162358826812890625 : Int) * (22407346353937637169025 : Int) * (597608439356180397994577380959430930332587872749523871287277602401286041906762704858676571301604859409225870473311139201 : Int) = (5648747158142022788912960449052190665616254432611790766926187351809359390505658225736606673395699654001962890625 : Int) * 662419910298502515498334304386034796215841404816947955497233564154508078736906724340229580316161 * 902159536670453499680641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P08LogP4 * (q11EdgeS005G014082P08LogY ^ 2)) = N3.frac (5648747158142022788912960449052190665616254432611790766926187351809359390505658225736606673395699654001962890625) (597608439356180397994577380959430930332587872749523871287277602401286041906762704858676571301604859409225870473311139201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (597608439356180397994577380959430930332587872749523871287277602401286041906762704858676571301604859409225870473311139201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (597608439356180397994577380959430930332587872749523871287277602401286041906762704858676571301604859409225870473311139201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5648747158142022788912960449052190665616254432611790766926187351809359390505658225736606673395699654001962890625 : Int) * 597608439356180397994577380959430930332587872749523871287277602401286041906762704858676571301604859409225870473311139201 = (5648747158142022788912960449052190665616254432611790766926187351809359390505658225736606673395699654001962890625 : Int) * 597608439356180397994577380959430930332587872749523871287277602401286041906762704858676571301604859409225870473311139201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P08LogP4 * (q11EdgeS005G014082P08LogY ^ 2)) = q11EdgeS005G014082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P08LogY ^ 2) 4 q11EdgeS005G014082P08LogP4 q11EdgeS005G014082P08LogP5 q11EdgeS005G014082P08LogP4_exact hBridge19
theorem q11EdgeS005G014082P08LogP6_exact : (q11EdgeS005G014082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P08LogP6 := by
  have hBridge1 : q11EdgeS005G014082P08LogP6 = N3.frac (126573434038309243889090013379186230210438110058286849319300804309296480999800553120736129123732469044536911639275004137183730712890625) (539138152759924516192120521404962413294829388402854300803842056870226281360998540549672021224191637956170887899012668578512715833811481395907841) := by simp only [q11EdgeS005G014082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P08LogP5 = N3.frac (5648747158142022788912960449052190665616254432611790766926187351809359390505658225736606673395699654001962890625) (597608439356180397994577380959430930332587872749523871287277602401286041906762704858676571301604859409225870473311139201) := by simp only [q11EdgeS005G014082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge10 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge9.trans hBridge8
  have hInt11 : (597608439356180397994577380959430930332587872749523871287277602401286041906762704858676571301604859409225870473311139201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (539138152759924516192120521404962413294829388402854300803842056870226281360998540549672021224191637956170887899012668578512715833811481395907841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5648747158142022788912960449052190665616254432611790766926187351809359390505658225736606673395699654001962890625 : Int) * (22407346353937637169025 : Int) * (539138152759924516192120521404962413294829388402854300803842056870226281360998540549672021224191637956170887899012668578512715833811481395907841 : Int) = (126573434038309243889090013379186230210438110058286849319300804309296480999800553120736129123732469044536911639275004137183730712890625 : Int) * 597608439356180397994577380959430930332587872749523871287277602401286041906762704858676571301604859409225870473311139201 * 902159536670453499680641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P08LogP5 * (q11EdgeS005G014082P08LogY ^ 2)) = N3.frac (126573434038309243889090013379186230210438110058286849319300804309296480999800553120736129123732469044536911639275004137183730712890625) (539138152759924516192120521404962413294829388402854300803842056870226281360998540549672021224191637956170887899012668578512715833811481395907841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (539138152759924516192120521404962413294829388402854300803842056870226281360998540549672021224191637956170887899012668578512715833811481395907841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (539138152759924516192120521404962413294829388402854300803842056870226281360998540549672021224191637956170887899012668578512715833811481395907841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (126573434038309243889090013379186230210438110058286849319300804309296480999800553120736129123732469044536911639275004137183730712890625 : Int) * 539138152759924516192120521404962413294829388402854300803842056870226281360998540549672021224191637956170887899012668578512715833811481395907841 = (126573434038309243889090013379186230210438110058286849319300804309296480999800553120736129123732469044536911639275004137183730712890625 : Int) * 539138152759924516192120521404962413294829388402854300803842056870226281360998540549672021224191637956170887899012668578512715833811481395907841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P08LogP5 * (q11EdgeS005G014082P08LogY ^ 2)) = q11EdgeS005G014082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P08LogY ^ 2) 5 q11EdgeS005G014082P08LogP5 q11EdgeS005G014082P08LogP6 q11EdgeS005G014082P08LogP5_exact hBridge19
def q11EdgeS005G014082P08LogPositive : QI := ⟨((103161665961 : Rat) / 274877906944), ((206323332007 : Rat) / 549755813888)⟩
theorem q11EdgeS005G014082P08LogPositive_exact : logPos q11EdgeS005G014082P08LogArgument q11EdgeS005G014082P08LogK = q11EdgeS005G014082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082P08LogArgument q11EdgeS005G014082P08LogK q11EdgeS005G014082P08LogDown q11EdgeS005G014082P08LogUp q11EdgeS005G014082P08LogY q11EdgeS005G014082P08LogH0 q11EdgeS005G014082P08LogP6 q11EdgeS005G014082P08LogPositive
    q11EdgeS005G014082P08LogDown_exact q11EdgeS005G014082P08LogUp_exact q11EdgeS005G014082P08LogY_exact q11EdgeS005G014082P08LogH0_exact q11EdgeS005G014082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P08LogDown = N3.frac (400064977983) (549755813888) := by simp only [q11EdgeS005G014082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P08LogUp = N3.frac (800129955967) (1099511627776) := by simp only [q11EdgeS005G014082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P08LogY = N3.frac (-149690835905) (949820791871) := by simp only [q11EdgeS005G014082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082P08LogH0 = N3.frac (59660488488184124715111881887400532672992443902530356803521214427047782883435918915691070476780349486427850384825396258724) (59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899) := by simp only [q11EdgeS005G014082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P08LogP6 = N3.frac (126573434038309243889090013379186230210438110058286849319300804309296480999800553120736129123732469044536911639275004137183730712890625) (539138152759924516192120521404962413294829388402854300803842056870226281360998540549672021224191637956170887899012668578512715833811481395907841) := by simp only [q11EdgeS005G014082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (400064977983 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (949820791871 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-149690835905 : Int) * 1 < (0 : Int) * 949820791871 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G014082P08LogY) = N3.frac (149690835905) (949820791871) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-149690835905) (949820791871))
  have hInt18 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-149690835905 : Int) * (59660488488184124715111881887400532672992443902530356803521214427047782883435918915691070476780349486427850384825396258724 : Int) * (56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029 : Int) = (-8930628392296911344155867585322614823362502945518589454556994434985528261198473880991597560413517407701422376576789493441255208685220 : Int) * 949820791871 * 59163235496261859401463160714983662102926199402202863257440482637727318148769507781008980558858881081513361176857802780899 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogH0) = N3.frac (-8930628392296911344155867585322614823362502945518589454556994434985528261198473880991597560413517407701422376576789493441255208685220) (56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-8930628392296911344155867585322614823362502945518589454556994434985528261198473880991597560413517407701422376576789493441255208685220 : Int) * (56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029 : Int) = (-17861256784593822688311735170645229646725005891037178909113988869971056522396947761983195120827034815402844753153578986882510417370440 : Int) * 1 * 56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogH0)) = N3.frac (-17861256784593822688311735170645229646725005891037178909113988869971056522396947761983195120827034815402844753153578986882510417370440) (56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (539138152759924516192120521404962413294829388402854300803842056870226281360998540549672021224191637956170887899012668578512715833811481395907841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (512084627182299668123786475211530804864686027882641695946143294295691742445259281400164782808494820385386772735237384348303827688713621295592769997557960511 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (149690835905 : Int) * (126573434038309243889090013379186230210438110058286849319300804309296480999800553120736129123732469044536911639275004137183730712890625 : Int) * (512084627182299668123786475211530804864686027882641695946143294295691742445259281400164782808494820385386772735237384348303827688713621295592769997557960511 : Int) = (18946883144560890510646397212518020528866244750893346746874917647197416403335094934924347557465528464866266976910199197467365942979019215087890625 : Int) * 949820791871 * 539138152759924516192120521404962413294829388402854300803842056870226281360998540549672021224191637956170887899012668578512715833811481395907841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G014082P08LogY) * q11EdgeS005G014082P08LogP6) = N3.frac (18946883144560890510646397212518020528866244750893346746874917647197416403335094934924347557465528464866266976910199197467365942979019215087890625) (512084627182299668123786475211530804864686027882641695946143294295691742445259281400164782808494820385386772735237384348303827688713621295592769997557960511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (949820791871 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-149690835905 : Int) * (-149690835905 : Int) * (902159536670453499680641 : Int) = (22407346353937637169025 : Int) * 949820791871 * 949820791871 := by decide +kernel
  have hBridge37 : (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) = N3.frac (22407346353937637169025) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G014082P08LogY ^ 2) = (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogY) := pow_two q11EdgeS005G014082P08LogY
  have hBridge39 : (q11EdgeS005G014082P08LogY ^ 2) = N3.frac (22407346353937637169025) (902159536670453499680641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 902159536670453499680641 - (22407346353937637169025 : Int) * 1) * (902159536670453499680641 : Int) = (879752190316515862511616 : Int) * 1 * 902159536670453499680641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G014082P08LogY ^ 2)) = N3.frac (879752190316515862511616) (902159536670453499680641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (512084627182299668123786475211530804864686027882641695946143294295691742445259281400164782808494820385386772735237384348303827688713621295592769997557960511 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (902159536670453499680641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (499365748605513887675083315527111385221537349561499623952264382618377435648783404587567187151147628858228678487002176924086241995258390174455945047348084736 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (879752190316515862511616 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (18946883144560890510646397212518020528866244750893346746874917647197416403335094934924347557465528464866266976910199197467365942979019215087890625 : Int) * 902159536670453499680641 * (499365748605513887675083315527111385221537349561499623952264382618377435648783404587567187151147628858228678487002176924086241995258390174455945047348084736 : Int) = (18946883144560890510646397212518020528866244750893346746874917647197416403335094934924347557465528464866266976910199197467365942979019215087890625 : Int) * 512084627182299668123786475211530804864686027882641695946143294295691742445259281400164782808494820385386772735237384348303827688713621295592769997557960511 * (879752190316515862511616 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G014082P08LogY) * q11EdgeS005G014082P08LogP6) / ((1 : Rat) - (q11EdgeS005G014082P08LogY ^ 2))) = N3.frac (18946883144560890510646397212518020528866244750893346746874917647197416403335094934924347557465528464866266976910199197467365942979019215087890625) (499365748605513887675083315527111385221537349561499623952264382618377435648783404587567187151147628858228678487002176924086241995258390174455945047348084736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (499365748605513887675083315527111385221537349561499623952264382618377435648783404587567187151147628858228678487002176924086241995258390174455945047348084736 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (249682874302756943837541657763555692610768674780749811976132191309188717824391702293783593575573814429114339243501088462043120997629195087227972523674042368 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (18946883144560890510646397212518020528866244750893346746874917647197416403335094934924347557465528464866266976910199197467365942979019215087890625 : Int) * (249682874302756943837541657763555692610768674780749811976132191309188717824391702293783593575573814429114339243501088462043120997629195087227972523674042368 : Int) = (18946883144560890510646397212518020528866244750893346746874917647197416403335094934924347557465528464866266976910199197467365942979019215087890625 : Int) * 1 * 499365748605513887675083315527111385221537349561499623952264382618377435648783404587567187151147628858228678487002176924086241995258390174455945047348084736 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G014082P08LogY) * q11EdgeS005G014082P08LogP6) / ((1 : Rat) - (q11EdgeS005G014082P08LogY ^ 2)))) = N3.frac (18946883144560890510646397212518020528866244750893346746874917647197416403335094934924347557465528464866266976910199197467365942979019215087890625) (249682874302756943837541657763555692610768674780749811976132191309188717824391702293783593575573814429114339243501088462043120997629195087227972523674042368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G014082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G014082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G014082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G014082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((800129955967 : Int) * 549755813888 - (400064977983 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G014082P08LogUp - q11EdgeS005G014082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (800129955966 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (400064977983 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (800129955966 : Int) = (1 : Int) * 1099511627776 * (400064977983 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082P08LogUp - q11EdgeS005G014082P08LogDown) / q11EdgeS005G014082P08LogDown) = N3.frac (1) (800129955966) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (249682874302756943837541657763555692610768674780749811976132191309188717824391702293783593575573814429114339243501088462043120997629195087227972523674042368 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-17861256784593822688311735170645229646725005891037178909113988869971056522396947761983195120827034815402844753153578986882510417370440 : Int) * 249682874302756943837541657763555692610768674780749811976132191309188717824391702293783593575573814429114339243501088462043120997629195087227972523674042368 - (18946883144560890510646397212518020528866244750893346746874917647197416403335094934924347557465528464866266976910199197467365942979019215087890625 : Int) * 56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029) * (749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104 : Int) = (-238083026997024662573547872717515916872630408848550401589201465064987985977880980162378298919327847966858037459070877422572929486751864127338073396970869315 : Int) * 56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029 * 249682874302756943837541657763555692610768674780749811976132191309188717824391702293783593575573814429114339243501088462043120997629195087227972523674042368 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082P08LogY) * q11EdgeS005G014082P08LogP6) / ((1 : Rat) - (q11EdgeS005G014082P08LogY ^ 2))))) = N3.frac (-238083026997024662573547872717515916872630408848550401589201465064987985977880980162378298919327847966858037459070877422572929486751864127338073396970869315) (749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G014082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (357174216703544059521019446034749545017388355418324201549719130481513096558177522125888243068085405009910115113498337452950173851436417227594336305152000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-238083026997024662573547872717515916872630408848550401589201465064987985977880980162378298919327847966858037459070877422572929486751864127338073396970869315 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104) * (357174216703544059521019446034749545017388355418324201549719130481513096558177522125888243068085405009910115113498337452950173851436417227594336305152000000000000000000000 : Int) = (134047467267109358734337199724320389393232804487436756238990448179858090310121200356913630373142948109737521960743696529166897603382872483658430203622406932591378571607009 : Int) * 749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082P08LogY) * q11EdgeS005G014082P08LogP6) / ((1 : Rat) - (q11EdgeS005G014082P08LogY ^ 2))))) + ((q11EdgeS005G014082P08LogK : Rat) * L2.lo)) = N3.frac (134047467267109358734337199724320389393232804487436756238990448179858090310121200356913630373142948109737521960743696529166897603382872483658430203622406932591378571607009) (357174216703544059521019446034749545017388355418324201549719130481513096558177522125888243068085405009910115113498337452950173851436417227594336305152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (249682874302756943837541657763555692610768674780749811976132191309188717824391702293783593575573814429114339243501088462043120997629195087227972523674042368 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-17861256784593822688311735170645229646725005891037178909113988869971056522396947761983195120827034815402844753153578986882510417370440 : Int) * 249682874302756943837541657763555692610768674780749811976132191309188717824391702293783593575573814429114339243501088462043120997629195087227972523674042368 + (18946883144560890510646397212518020528866244750893346746874917647197416403335094934924347557465528464866266976910199197467365942979019215087890625 : Int) * 56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029) * (749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104 : Int) = (-238083026883343363706182529653637533597522285675352933083841384583738480094696481742367729309781762622064866669873275561111734301947668469463958106443525565 : Int) * 56194471188709894957072605406340320473428855822472770400965649751618588143833403664816845969777786552984041612069906716918634093272029 * 249682874302756943837541657763555692610768674780749811976132191309188717824391702293783593575573814429114339243501088462043120997629195087227972523674042368 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P08LogY) * q11EdgeS005G014082P08LogP6) / ((1 : Rat) - (q11EdgeS005G014082P08LogY ^ 2))))) = N3.frac (-238083026883343363706182529653637533597522285675352933083841384583738480094696481742367729309781762622064866669873275561111734301947668469463958106443525565) (749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (800129955966 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-238083026883343363706182529653637533597522285675352933083841384583738480094696481742367729309781762622064866669873275561111734301947668469463958106443525565 : Int) * 800129955966 + (1 : Int) * 749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104) * (749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104 : Int) = (-238083026882407205001808136467611944597308004104523217019879320173662691401353093197811286884326228467320372133602400293489941843417006599602745100144127421 : Int) * 749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104 * 800129955966 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P08LogY) * q11EdgeS005G014082P08LogP6) / ((1 : Rat) - (q11EdgeS005G014082P08LogY ^ 2))))) + ((q11EdgeS005G014082P08LogUp - q11EdgeS005G014082P08LogDown) / q11EdgeS005G014082P08LogDown)) = N3.frac (-238083026882407205001808136467611944597308004104523217019879320173662691401353093197811286884326228467320372133602400293489941843417006599602745100144127421) (749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G014082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (357174216703544059521019446034749545017388355418324201549719130481513096558177522125888243068085405009910115113498337452950173851436417227594336305152000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-238083026882407205001808136467611944597308004104523217019879320173662691401353093197811286884326228467320372133602400293489941843417006599602745100144127421 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104) * (357174216703544059521019446034749545017388355418324201549719130481513096558177522125888243068085405009910115113498337452950173851436417227594336305152000000000000000000000 : Int) = (134047467321763221483670001959357355291191097313764009412415383957363747512105741076181751228700768719030036812406903856232523109338263792023993434050925933246402107130911 : Int) * 749048622908270831512624973290667077832306024342249435928396573927566153473175106881350780726721443287343017730503265386129362992887585261683917571022127104 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P08LogY) * q11EdgeS005G014082P08LogP6) / ((1 : Rat) - (q11EdgeS005G014082P08LogY ^ 2))))) + ((q11EdgeS005G014082P08LogUp - q11EdgeS005G014082P08LogDown) / q11EdgeS005G014082P08LogDown)) + ((q11EdgeS005G014082P08LogK : Rat) * L2.hi)) = N3.frac (134047467321763221483670001959357355291191097313764009412415383957363747512105741076181751228700768719030036812406903856232523109338263792023993434050925933246402107130911) (357174216703544059521019446034749545017388355418324201549719130481513096558177522125888243068085405009910115113498337452950173851436417227594336305152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (357174216703544059521019446034749545017388355418324201549719130481513096558177522125888243068085405009910115113498337452950173851436417227594336305152000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (412646663844 : Int) * 357174216703544059521019446034749545017388355418324201549719130481513096558177522125888243068085405009910115113498337452950173851436417227594336305152000000000000000000000 ≤ (134047467267109358734337199724320389393232804487436756238990448179858090310121200356913630373142948109737521960743696529166897603382872483658430203622406932591378571607009 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (134047467267109358734337199724320389393232804487436756238990448179858090310121200356913630373142948109737521960743696529166897603382872483658430203622406932591378571607009 : Int) * 1099511627776 < ((412646663844 : Int)+1) * 357174216703544059521019446034749545017388355418324201549719130481513096558177522125888243068085405009910115113498337452950173851436417227594336305152000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082P08LogY) * q11EdgeS005G014082P08LogP6) / ((1 : Rat) - (q11EdgeS005G014082P08LogY ^ 2))))) + ((q11EdgeS005G014082P08LogK : Rat) * L2.lo))) = N3.frac (412646663844) 1099511627776 := root129_rdn_cert (412646663844 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (357174216703544059521019446034749545017388355418324201549719130481513096558177522125888243068085405009910115113498337452950173851436417227594336305152000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((412646664014 : Int)-1) * 357174216703544059521019446034749545017388355418324201549719130481513096558177522125888243068085405009910115113498337452950173851436417227594336305152000000000000000000000 < (134047467321763221483670001959357355291191097313764009412415383957363747512105741076181751228700768719030036812406903856232523109338263792023993434050925933246402107130911 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (134047467321763221483670001959357355291191097313764009412415383957363747512105741076181751228700768719030036812406903856232523109338263792023993434050925933246402107130911 : Int) * 1099511627776 ≤ (412646664014 : Int) * 357174216703544059521019446034749545017388355418324201549719130481513096558177522125888243068085405009910115113498337452950173851436417227594336305152000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P08LogY) * q11EdgeS005G014082P08LogP6) / ((1 : Rat) - (q11EdgeS005G014082P08LogY ^ 2))))) + ((q11EdgeS005G014082P08LogUp - q11EdgeS005G014082P08LogDown) / q11EdgeS005G014082P08LogDown)) + ((q11EdgeS005G014082P08LogK : Rat) * L2.hi))) = N3.frac (412646664014) 1099511627776 := root129_rup_cert (412646664014 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G014082P08LogPositive.lo = N3.frac (103161665961) (274877906944) := by simp only [q11EdgeS005G014082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G014082P08LogPositive.hi = N3.frac (206323332007) (549755813888) := by simp only [q11EdgeS005G014082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (412646663844 : Int) * 274877906944 = (103161665961 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082P08LogY) * q11EdgeS005G014082P08LogP6) / ((1 : Rat) - (q11EdgeS005G014082P08LogY ^ 2))))) + ((q11EdgeS005G014082P08LogK : Rat) * L2.lo))) = q11EdgeS005G014082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (412646664014 : Int) * 549755813888 = (206323332007 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G014082P08LogY * q11EdgeS005G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P08LogY) * q11EdgeS005G014082P08LogP6) / ((1 : Rat) - (q11EdgeS005G014082P08LogY ^ 2))))) + ((q11EdgeS005G014082P08LogUp - q11EdgeS005G014082P08LogDown) / q11EdgeS005G014082P08LogDown)) + ((q11EdgeS005G014082P08LogK : Rat) * L2.hi))) = q11EdgeS005G014082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G014082P08LogValue : QI := ⟨((103161665961 : Rat) / 274877906944), ((206323332007 : Rat) / 549755813888)⟩
theorem q11EdgeS005G014082P08LogValue_exact : logI q11EdgeS005G014082P08LogArgument = q11EdgeS005G014082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082P08LogArgument q11EdgeS005G014082P08LogK q11EdgeS005G014082P08LogPositive q11EdgeS005G014082P08LogValue q11EdgeS005G014082P08LogK_exact q11EdgeS005G014082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P08LogArgument = N3.frac (75436172441340164021270684854425163894001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830923299199166392004419872000025000000 < (75436172441340164021270684854425163894001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P08LogPositive.lo = N3.frac (103161665961) (274877906944) := by simp only [q11EdgeS005G014082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082P08LogPositive.hi = N3.frac (206323332007) (549755813888) := by simp only [q11EdgeS005G014082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082P08LogValue.lo = N3.frac (103161665961) (274877906944) := by simp only [q11EdgeS005G014082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082P08LogValue.hi = N3.frac (206323332007) (549755813888) := by simp only [q11EdgeS005G014082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (103161665961 : Int) * 274877906944 = (103161665961 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082P08LogPositive.lo = q11EdgeS005G014082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (206323332007 : Int) * 549755813888 = (206323332007 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082P08LogPositive.hi = q11EdgeS005G014082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082P08AtanMagnitude : Rat := ((119040838993677447001 : Rat) / 247518587368750000000)
def q11EdgeS005G014082P08AtanReduced : Rat := ((119040838993677447001 : Rat) / 247518587368750000000)
def q11EdgeS005G014082P08AtanRatio : Rat := ((-9436909381395105998 : Rat) / 614078013731177447001)
def q11EdgeS005G014082P08AtanDown : Rat := ((-4224215557 : Rat) / 274877906944)
def q11EdgeS005G014082P08AtanUp : Rat := ((-16896862227 : Rat) / 1099511627776)
def q11EdgeS005G014082P08AtanIndex : Nat := 2
theorem q11EdgeS005G014082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082P08AtanArgument = q11EdgeS005G014082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082P08AtanArgument = N3.frac (-119040838993677447001) (247518587368750000000) := by simp only [q11EdgeS005G014082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-119040838993677447001 : Int) * 1 < (0 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G014082P08AtanArgument) = N3.frac (119040838993677447001) (247518587368750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-119040838993677447001) (247518587368750000000))
  have hBridge8 : q11EdgeS005G014082P08AtanMagnitude = N3.frac (119040838993677447001) (247518587368750000000) := by simp only [q11EdgeS005G014082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (119040838993677447001 : Int) * 247518587368750000000 = (119040838993677447001 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G014082P08AtanArgument) = q11EdgeS005G014082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G014082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082P08AtanMagnitude = q11EdgeS005G014082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G014082P08AtanMagnitude = N3.frac (119040838993677447001) (247518587368750000000) := by simp only [q11EdgeS005G014082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (119040838993677447001 : Int) * 1 ≤ (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P08AtanReduced = N3.frac (119040838993677447001) (247518587368750000000) := by simp only [q11EdgeS005G014082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (119040838993677447001 : Int) * 247518587368750000000 = (119040838993677447001 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P08AtanMagnitude = q11EdgeS005G014082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P08AtanIndex_exact : atIdx q11EdgeS005G014082P08AtanReduced = q11EdgeS005G014082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G014082P08AtanReduced = N3.frac (119040838993677447001) (247518587368750000000) := by simp only [q11EdgeS005G014082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 247518587368750000000 ≤ (119040838993677447001 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 247518587368750000000 ≤ (119040838993677447001 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (119040838993677447001 : Int) * 8 < (5 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G014082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G014082P08AtanIndex]
theorem q11EdgeS005G014082P08AtanRatio_exact : (q11EdgeS005G014082P08AtanReduced - (q11EdgeS005G014082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082P08AtanReduced * ((q11EdgeS005G014082P08AtanIndex : Rat) / 4)) = q11EdgeS005G014082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G014082P08AtanReduced = N3.frac (119040838993677447001) (247518587368750000000) := by simp only [q11EdgeS005G014082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G014082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G014082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G014082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((119040838993677447001 : Int) * 2 - (1 : Int) * 247518587368750000000) * (247518587368750000000 : Int) = (-4718454690697552999 : Int) * 247518587368750000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082P08AtanReduced - ((q11EdgeS005G014082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4718454690697552999) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (119040838993677447001 : Int) * (1 : Int) * (495037174737500000000 : Int) = (119040838993677447001 : Int) * 247518587368750000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P08AtanReduced * ((q11EdgeS005G014082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (119040838993677447001) (495037174737500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 495037174737500000000 + (119040838993677447001 : Int) * 1) * (495037174737500000000 : Int) = (614078013731177447001 : Int) * 1 * 495037174737500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082P08AtanReduced * ((q11EdgeS005G014082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (614078013731177447001) (495037174737500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (614078013731177447001 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (614078013731177447001 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-4718454690697552999 : Int) * 495037174737500000000 * (614078013731177447001 : Int) = (-9436909381395105998 : Int) * 247518587368750000000 * (614078013731177447001 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082P08AtanReduced - ((q11EdgeS005G014082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P08AtanReduced * ((q11EdgeS005G014082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9436909381395105998) (614078013731177447001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082P08AtanRatio = N3.frac (-9436909381395105998) (614078013731177447001) := by simp only [q11EdgeS005G014082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (614078013731177447001 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (614078013731177447001 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-9436909381395105998 : Int) * 614078013731177447001 = (-9436909381395105998 : Int) * 614078013731177447001 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082P08AtanReduced - ((q11EdgeS005G014082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P08AtanReduced * ((q11EdgeS005G014082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082P08AtanDown_exact : rdn q11EdgeS005G014082P08AtanRatio = q11EdgeS005G014082P08AtanDown := by
  have hBridge1 : q11EdgeS005G014082P08AtanRatio = N3.frac (-9436909381395105998) (614078013731177447001) := by simp only [q11EdgeS005G014082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (614078013731177447001 : Nat) := by decide +kernel
  have hInt3 : (-16896862228 : Int) * 614078013731177447001 ≤ (-9436909381395105998 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-9436909381395105998 : Int) * 1099511627776 < ((-16896862228 : Int)+1) * 614078013731177447001 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082P08AtanRatio) = N3.frac (-16896862228) 1099511627776 := root129_rdn_cert (-16896862228 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-16896862228 : Int) * 274877906944 = (-4224215557 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082P08AtanRatio) = q11EdgeS005G014082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082P08AtanUp_exact : rup q11EdgeS005G014082P08AtanRatio = q11EdgeS005G014082P08AtanUp := by
  have hBridge1 : q11EdgeS005G014082P08AtanRatio = N3.frac (-9436909381395105998) (614078013731177447001) := by simp only [q11EdgeS005G014082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (614078013731177447001 : Nat) := by decide +kernel
  have hInt3 : ((-16896862227 : Int)-1) * 614078013731177447001 < (-9436909381395105998 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-9436909381395105998 : Int) * 1099511627776 ≤ (-16896862227 : Int) * 614078013731177447001 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082P08AtanRatio) = N3.frac (-16896862227) 1099511627776 := root129_rup_cert (-16896862227 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P08AtanUp = N3.frac (-16896862227) (1099511627776) := by simp only [q11EdgeS005G014082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-16896862227 : Int) * 1099511627776 = (-16896862227 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082P08AtanRatio) = q11EdgeS005G014082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082P08AtanH0 : Rat := ((8532325335066330620562359705874921383251161837735187954478623626192283346108589515990124329305445969464754723061455773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G014082P08AtanH1 : Rat := ((37639091602556219775682549343856260165596897618219637098525394649407091256595183931361182366683 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G014082P08AtanH2 : Rat := ((298881471654774849040545426045175265420662729746637519359566206960681453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G014082P08AtanH3 : Rat := ((565086290790248625132845097400012683331336114639 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G014082P08AtanH4 : Rat := ((830975905011409550228255 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G014082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P08AtanP1 : Rat := ((17843997072000820249 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G014082P08AtanP2 : Rat := ((318408231505573846225508622528808422001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G014082P08AtanP3 : Rat := ((5681675550686419037761238327556603345056905013651337898249 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G014082P08AtanP4 : Rat := ((101383801890507109288665369136543511621437758713313773066518332423187700844001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G014082P08AtanP5 : Rat := ((1809092264082520082704245736226168508053902219589477426716372421902728037362417560053501590976249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G014082P08AtanP6 : Rat := ((32281437063267823028276280182203553262353333403021498949578760120163614445269978835205985038368745102169424677266001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G014082P08AtanH6_exact : hsum (-q11EdgeS005G014082P08AtanDown ^ 2) 6 0 = q11EdgeS005G014082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge8 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (-17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082P08AtanH5_exact : hsum (-q11EdgeS005G014082P08AtanDown ^ 2) 5 1 = q11EdgeS005G014082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge8 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (-17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-17843997072000820249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH6)) = q11EdgeS005G014082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P08AtanDown ^ 2) 5 0 q11EdgeS005G014082P08AtanH6 q11EdgeS005G014082P08AtanH5 q11EdgeS005G014082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_abf43750abd6125d : q11EdgeS005G014082P08AtanH4 = N3.frac (830975905011409550228255) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanH4_exact : hsum (-q11EdgeS005G014082P08AtanDown ^ 2) 4 2 = q11EdgeS005G014082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge8 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (-17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P08AtanH4 = N3.frac (830975905011409550228255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_abf43750abd6125d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17843997072000820249 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-17843997072000820249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH5) = N3.frac (-17843997072000820249) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-17843997072000820249 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830975905011409550228255 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH5)) = N3.frac (830975905011409550228255) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830975905011409550228255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830975905011409550228255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH5)) = q11EdgeS005G014082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P08AtanDown ^ 2) 4 1 q11EdgeS005G014082P08AtanH5 q11EdgeS005G014082P08AtanH4 q11EdgeS005G014082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5f1963d8f22a785f : q11EdgeS005G014082P08AtanH3 = N3.frac (565086290790248625132845097400012683331336114639) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanH3_exact : hsum (-q11EdgeS005G014082P08AtanDown ^ 2) 3 3 = q11EdgeS005G014082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge8 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (-17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P08AtanH3 = N3.frac (565086290790248625132845097400012683331336114639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5f1963d8f22a785f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P08AtanH4 = N3.frac (830975905011409550228255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_abf43750abd6125d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17843997072000820249 : Int) * (830975905011409550228255 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-14827931615926823748020928855341525175935495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH4) = N3.frac (-14827931615926823748020928855341525175935495) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-14827931615926823748020928855341525175935495 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565086290790248625132845097400012683331336114639 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH4)) = N3.frac (565086290790248625132845097400012683331336114639) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565086290790248625132845097400012683331336114639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565086290790248625132845097400012683331336114639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH4)) = q11EdgeS005G014082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P08AtanDown ^ 2) 3 2 q11EdgeS005G014082P08AtanH4 q11EdgeS005G014082P08AtanH3 q11EdgeS005G014082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0615cfaee6288977 : q11EdgeS005G014082P08AtanH2 = N3.frac (298881471654774849040545426045175265420662729746637519359566206960681453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanH2_exact : hsum (-q11EdgeS005G014082P08AtanDown ^ 2) 2 4 = q11EdgeS005G014082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge8 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (-17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P08AtanH2 = N3.frac (298881471654774849040545426045175265420662729746637519359566206960681453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0615cfaee6288977
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P08AtanH3 = N3.frac (565086290790248625132845097400012683331336114639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5f1963d8f22a785f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17843997072000820249 : Int) * (565086290790248625132845097400012683331336114639 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-10083398118289000544487447939679897725185522098469662182124696525111 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH3) = N3.frac (-10083398118289000544487447939679897725185522098469662182124696525111) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-10083398118289000544487447939679897725185522098469662182124696525111 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298881471654774849040545426045175265420662729746637519359566206960681453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH3)) = N3.frac (298881471654774849040545426045175265420662729746637519359566206960681453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298881471654774849040545426045175265420662729746637519359566206960681453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298881471654774849040545426045175265420662729746637519359566206960681453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH3)) = q11EdgeS005G014082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P08AtanDown ^ 2) 2 3 q11EdgeS005G014082P08AtanH3 q11EdgeS005G014082P08AtanH2 q11EdgeS005G014082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2fa183067b6d0f9c : q11EdgeS005G014082P08AtanH1 = N3.frac (37639091602556219775682549343856260165596897618219637098525394649407091256595183931361182366683) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanH1_exact : hsum (-q11EdgeS005G014082P08AtanDown ^ 2) 1 5 = q11EdgeS005G014082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge8 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (-17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P08AtanH1 = N3.frac (37639091602556219775682549343856260165596897618219637098525394649407091256595183931361182366683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2fa183067b6d0f9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P08AtanH2 = N3.frac (298881471654774849040545426045175265420662729746637519359566206960681453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0615cfaee6288977
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17843997072000820249 : Int) * (298881471654774849040545426045175265420662729746637519359566206960681453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-5333240105083098558326977949048250634238296726864813230480854661875163031278398908001141797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH2) = N3.frac (-5333240105083098558326977949048250634238296726864813230480854661875163031278398908001141797) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-5333240105083098558326977949048250634238296726864813230480854661875163031278398908001141797 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37639091602556219775682549343856260165596897618219637098525394649407091256595183931361182366683 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH2)) = N3.frac (37639091602556219775682549343856260165596897618219637098525394649407091256595183931361182366683) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37639091602556219775682549343856260165596897618219637098525394649407091256595183931361182366683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37639091602556219775682549343856260165596897618219637098525394649407091256595183931361182366683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH2)) = q11EdgeS005G014082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P08AtanDown ^ 2) 1 4 q11EdgeS005G014082P08AtanH2 q11EdgeS005G014082P08AtanH1 q11EdgeS005G014082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_26574217fecb44f3 : q11EdgeS005G014082P08AtanH0 = N3.frac (8532325335066330620562359705874921383251161837735187954478623626192283346108589515990124329305445969464754723061455773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanH0_exact : hsum (-q11EdgeS005G014082P08AtanDown ^ 2) 0 6 = q11EdgeS005G014082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge8 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (-17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P08AtanH0 = N3.frac (8532325335066330620562359705874921383251161837735187954478623626192283346108589515990124329305445969464754723061455773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_26574217fecb44f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P08AtanH1 = N3.frac (37639091602556219775682549343856260165596897618219637098525394649407091256595183931361182366683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2fa183067b6d0f9c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17843997072000820249 : Int) * (37639091602556219775682549343856260165596897618219637098525394649407091256595183931361182366683 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-671631840348783846819915812429981411419198024985339548928664164680775031275157044277706518068573997430651089364067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH1) = N3.frac (-671631840348783846819915812429981411419198024985339548928664164680775031275157044277706518068573997430651089364067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-671631840348783846819915812429981411419198024985339548928664164680775031275157044277706518068573997430651089364067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532325335066330620562359705874921383251161837735187954478623626192283346108589515990124329305445969464754723061455773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH1)) = N3.frac (8532325335066330620562359705874921383251161837735187954478623626192283346108589515990124329305445969464754723061455773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532325335066330620562359705874921383251161837735187954478623626192283346108589515990124329305445969464754723061455773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532325335066330620562359705874921383251161837735187954478623626192283346108589515990124329305445969464754723061455773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P08AtanDown ^ 2)) * q11EdgeS005G014082P08AtanH1)) = q11EdgeS005G014082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P08AtanDown ^ 2) 0 5 q11EdgeS005G014082P08AtanH1 q11EdgeS005G014082P08AtanH0 q11EdgeS005G014082P08AtanH1_exact hBridge33
theorem q11EdgeS005G014082P08AtanP0_exact : (q11EdgeS005G014082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G014082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3e2a5f2e6be95040 : q11EdgeS005G014082P08AtanP1 = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanP1_exact : (q11EdgeS005G014082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G014082P08AtanP1 = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3e2a5f2e6be95040
  have hBridge2 : q11EdgeS005G014082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge10 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17843997072000820249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P08AtanP0 * (q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17843997072000820249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (17843997072000820249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P08AtanP0 * (q11EdgeS005G014082P08AtanDown ^ 2)) = q11EdgeS005G014082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P08AtanDown ^ 2) 0 q11EdgeS005G014082P08AtanP0 q11EdgeS005G014082P08AtanP1 q11EdgeS005G014082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_236ef5454e6b1e0b : q11EdgeS005G014082P08AtanP2 = N3.frac (318408231505573846225508622528808422001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanP2_exact : (q11EdgeS005G014082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G014082P08AtanP2 = N3.frac (318408231505573846225508622528808422001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_236ef5454e6b1e0b
  have hBridge2 : q11EdgeS005G014082P08AtanP1 = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3e2a5f2e6be95040
  have hBridge3 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge10 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17843997072000820249 : Int) * (17843997072000820249 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (318408231505573846225508622528808422001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P08AtanP1 * (q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (318408231505573846225508622528808422001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (318408231505573846225508622528808422001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (318408231505573846225508622528808422001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P08AtanP1 * (q11EdgeS005G014082P08AtanDown ^ 2)) = q11EdgeS005G014082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P08AtanDown ^ 2) 1 q11EdgeS005G014082P08AtanP1 q11EdgeS005G014082P08AtanP2 q11EdgeS005G014082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_24fe7ec6b9df8bb1 : q11EdgeS005G014082P08AtanP3 = N3.frac (5681675550686419037761238327556603345056905013651337898249) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanP3_exact : (q11EdgeS005G014082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G014082P08AtanP3 = N3.frac (5681675550686419037761238327556603345056905013651337898249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_24fe7ec6b9df8bb1
  have hBridge2 : q11EdgeS005G014082P08AtanP2 = N3.frac (318408231505573846225508622528808422001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_236ef5454e6b1e0b
  have hBridge3 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge10 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (318408231505573846225508622528808422001 : Int) * (17843997072000820249 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (5681675550686419037761238327556603345056905013651337898249 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P08AtanP2 * (q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (5681675550686419037761238327556603345056905013651337898249) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5681675550686419037761238327556603345056905013651337898249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (5681675550686419037761238327556603345056905013651337898249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P08AtanP2 * (q11EdgeS005G014082P08AtanDown ^ 2)) = q11EdgeS005G014082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P08AtanDown ^ 2) 2 q11EdgeS005G014082P08AtanP2 q11EdgeS005G014082P08AtanP3 q11EdgeS005G014082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_02e1f2681e84a50d : q11EdgeS005G014082P08AtanP4 = N3.frac (101383801890507109288665369136543511621437758713313773066518332423187700844001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanP4_exact : (q11EdgeS005G014082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G014082P08AtanP4 = N3.frac (101383801890507109288665369136543511621437758713313773066518332423187700844001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_02e1f2681e84a50d
  have hBridge2 : q11EdgeS005G014082P08AtanP3 = N3.frac (5681675550686419037761238327556603345056905013651337898249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_24fe7ec6b9df8bb1
  have hBridge3 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge10 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5681675550686419037761238327556603345056905013651337898249 : Int) * (17843997072000820249 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (101383801890507109288665369136543511621437758713313773066518332423187700844001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P08AtanP3 * (q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (101383801890507109288665369136543511621437758713313773066518332423187700844001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101383801890507109288665369136543511621437758713313773066518332423187700844001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (101383801890507109288665369136543511621437758713313773066518332423187700844001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P08AtanP3 * (q11EdgeS005G014082P08AtanDown ^ 2)) = q11EdgeS005G014082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P08AtanDown ^ 2) 3 q11EdgeS005G014082P08AtanP3 q11EdgeS005G014082P08AtanP4 q11EdgeS005G014082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_886de31989c43b17 : q11EdgeS005G014082P08AtanP5 = N3.frac (1809092264082520082704245736226168508053902219589477426716372421902728037362417560053501590976249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanP5_exact : (q11EdgeS005G014082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G014082P08AtanP5 = N3.frac (1809092264082520082704245736226168508053902219589477426716372421902728037362417560053501590976249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_886de31989c43b17
  have hBridge2 : q11EdgeS005G014082P08AtanP4 = N3.frac (101383801890507109288665369136543511621437758713313773066518332423187700844001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_02e1f2681e84a50d
  have hBridge3 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge10 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101383801890507109288665369136543511621437758713313773066518332423187700844001 : Int) * (17843997072000820249 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1809092264082520082704245736226168508053902219589477426716372421902728037362417560053501590976249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P08AtanP4 * (q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (1809092264082520082704245736226168508053902219589477426716372421902728037362417560053501590976249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1809092264082520082704245736226168508053902219589477426716372421902728037362417560053501590976249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1809092264082520082704245736226168508053902219589477426716372421902728037362417560053501590976249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P08AtanP4 * (q11EdgeS005G014082P08AtanDown ^ 2)) = q11EdgeS005G014082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P08AtanDown ^ 2) 4 q11EdgeS005G014082P08AtanP4 q11EdgeS005G014082P08AtanP5 q11EdgeS005G014082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c5c901d0c4c806b0 : q11EdgeS005G014082P08AtanP6 = N3.frac (32281437063267823028276280182203553262353333403021498949578760120163614445269978835205985038368745102169424677266001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanP6_exact : (q11EdgeS005G014082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G014082P08AtanP6 = N3.frac (32281437063267823028276280182203553262353333403021498949578760120163614445269978835205985038368745102169424677266001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c5c901d0c4c806b0
  have hBridge2 : q11EdgeS005G014082P08AtanP5 = N3.frac (1809092264082520082704245736226168508053902219589477426716372421902728037362417560053501590976249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_886de31989c43b17
  have hBridge3 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4224215557 : Int) * (-4224215557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17843997072000820249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P08AtanDown ^ 2) = (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanDown) := pow_two q11EdgeS005G014082P08AtanDown
  have hBridge10 : (q11EdgeS005G014082P08AtanDown ^ 2) = N3.frac (17843997072000820249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1809092264082520082704245736226168508053902219589477426716372421902728037362417560053501590976249 : Int) * (17843997072000820249 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (32281437063267823028276280182203553262353333403021498949578760120163614445269978835205985038368745102169424677266001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P08AtanP5 * (q11EdgeS005G014082P08AtanDown ^ 2)) = N3.frac (32281437063267823028276280182203553262353333403021498949578760120163614445269978835205985038368745102169424677266001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32281437063267823028276280182203553262353333403021498949578760120163614445269978835205985038368745102169424677266001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (32281437063267823028276280182203553262353333403021498949578760120163614445269978835205985038368745102169424677266001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P08AtanP5 * (q11EdgeS005G014082P08AtanDown ^ 2)) = q11EdgeS005G014082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P08AtanDown ^ 2) 5 q11EdgeS005G014082P08AtanP5 q11EdgeS005G014082P08AtanP6 q11EdgeS005G014082P08AtanP5_exact hBridge19
def q11EdgeS005G014082P08AtanSeries : QI := ⟨((-35402709465779188790209536709528226005307415133034677084311361770118981811854413640755490095854385038370831910072678263658698221663474138580772877073853 : Rat) / (45045 * 2 ^ 494)), ((-35402709463683799968711272516123281727767380198167727975956581908894673817855521140422459671992166720657388288810068000960330941769917780290308211114563 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G014082P08AtanShifted : QI := ⟨((98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867 : Rat) / (4295825958251953125 * 2 ^ 494)), ((19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G014082P08AtanPositive : QI := ⟨((98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867 : Rat) / (4295825958251953125 * 2 ^ 494)), ((19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G014082P08AtanValue : QI := ⟨((-123222601253 : Rat) / 274877906944), ((-246445202505 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_900939209959725e : q11EdgeS005G014082P08AtanSeries.lo = N3.frac (-35402709465779188790209536709528226005307415133034677084311361770118981811854413640755490095854385038370831910072678263658698221663474138580772877073853) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_421607ef82554dc0 : q11EdgeS005G014082P08AtanSeries.hi = N3.frac (-35402709463683799968711272516123281727767380198167727975956581908894673817855521140422459671992166720657388288810068000960330941769917780290308211114563) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanSeries_exact : atser q11EdgeS005G014082P08AtanRatio = q11EdgeS005G014082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082P08AtanRatio q11EdgeS005G014082P08AtanDown q11EdgeS005G014082P08AtanUp q11EdgeS005G014082P08AtanH0 q11EdgeS005G014082P08AtanP6 q11EdgeS005G014082P08AtanSeries
    q11EdgeS005G014082P08AtanDown_exact q11EdgeS005G014082P08AtanUp_exact q11EdgeS005G014082P08AtanH0_exact q11EdgeS005G014082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P08AtanDown = N3.frac (-4224215557) (274877906944) := by simp only [q11EdgeS005G014082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P08AtanUp = N3.frac (-16896862227) (1099511627776) := by simp only [q11EdgeS005G014082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P08AtanH0 = N3.frac (8532325335066330620562359705874921383251161837735187954478623626192283346108589515990124329305445969464754723061455773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_26574217fecb44f3
  have hBridge7 : q11EdgeS005G014082P08AtanP6 = N3.frac (32281437063267823028276280182203553262353333403021498949578760120163614445269978835205985038368745102169424677266001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c5c901d0c4c806b0
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-4224215557 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-4224215557 : Int) * (8532325335066330620562359705874921383251161837735187954478623626192283346108589515990124329305445969464754723061455773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-36042381417772431434284983958186787203281517073285690603627609745709195983983919244772583450216255869035963864345428143374060561 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanH0) = N3.frac (-36042381417772431434284983958186787203281517073285690603627609745709195983983919244772583450216255869035963864345428143374060561) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G014082P08AtanDown) = N3.frac (4224215557) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4224215557) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4224215557 : Int) * (32281437063267823028276280182203553262353333403021498949578760120163614445269978835205985038368745102169424677266001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (136363748644972331293567513639755044231511053391851166668269757096366329525059369660737861298586494963151638171446745651377557 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G014082P08AtanDown) * q11EdgeS005G014082P08AtanP6) = N3.frac (136363748644972331293567513639755044231511053391851166668269757096366329525059369660737861298586494963151638171446745651377557) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (136363748644972331293567513639755044231511053391851166668269757096366329525059369660737861298586494963151638171446745651377557 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (136363748644972331293567513639755044231511053391851166668269757096366329525059369660737861298586494963151638171446745651377557 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G014082P08AtanDown) * q11EdgeS005G014082P08AtanP6) / (13 : Rat)) = N3.frac (136363748644972331293567513639755044231511053391851166668269757096366329525059369660737861298586494963151638171446745651377557) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-36042381417772431434284983958186787203281517073285690603627609745709195983983919244772583450216255869035963864345428143374060561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (136363748644972331293567513639755044231511053391851166668269757096366329525059369660737861298586494963151638171446745651377557 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-35402709465779188790209536709528226005307415133034677084311361770118981811854413640755490095854385038370831910072678263658698221663474138580772877073853 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanH0) - (((-q11EdgeS005G014082P08AtanDown) * q11EdgeS005G014082P08AtanP6) / (13 : Rat))) = N3.frac (-35402709465779188790209536709528226005307415133034677084311361770118981811854413640755490095854385038370831910072678263658698221663474138580772877073853) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-36042381417772431434284983958186787203281517073285690603627609745709195983983919244772583450216255869035963864345428143374060561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (136363748644972331293567513639755044231511053391851166668269757096366329525059369660737861298586494963151638171446745651377557 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-35402709465779188790208591708750116347051550710165153581854837398518976283269402531338812277190776376939082996693879059248603580810946012633408830603843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanH0) + (((-q11EdgeS005G014082P08AtanDown) * q11EdgeS005G014082P08AtanP6) / (13 : Rat))) = N3.frac (-35402709465779188790208591708750116347051550710165153581854837398518976283269402531338812277190776376939082996693879059248603580810946012633408830603843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-16896862227 : Int) * 274877906944 - (-4224215557 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G014082P08AtanUp - q11EdgeS005G014082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-35402709465779188790208591708750116347051550710165153581854837398518976283269402531338812277190776376939082996693879059248603580810946012633408830603843 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-35402709463683799968711272516123281727767380198167727975956581908894673817855521140422459671992166720657388288810068000960330941769917780290308211114563 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanH0) + (((-q11EdgeS005G014082P08AtanDown) * q11EdgeS005G014082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P08AtanUp - q11EdgeS005G014082P08AtanDown)) = N3.frac (-35402709463683799968711272516123281727767380198167727975956581908894673817855521140422459671992166720657388288810068000960330941769917780290308211114563) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G014082P08AtanSeries.lo = N3.frac (-35402709465779188790209536709528226005307415133034677084311361770118981811854413640755490095854385038370831910072678263658698221663474138580772877073853) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_900939209959725e
  have hBridge53 : q11EdgeS005G014082P08AtanSeries.hi = N3.frac (-35402709463683799968711272516123281727767380198167727975956581908894673817855521140422459671992166720657388288810068000960330941769917780290308211114563) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_421607ef82554dc0
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-35402709465779188790209536709528226005307415133034677084311361770118981811854413640755490095854385038370831910072678263658698221663474138580772877073853 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-35402709465779188790209536709528226005307415133034677084311361770118981811854413640755490095854385038370831910072678263658698221663474138580772877073853 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanH0) - (((-q11EdgeS005G014082P08AtanDown) * q11EdgeS005G014082P08AtanP6) / (13 : Rat))) = q11EdgeS005G014082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-35402709463683799968711272516123281727767380198167727975956581908894673817855521140422459671992166720657388288810068000960330941769917780290308211114563 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-35402709463683799968711272516123281727767380198167727975956581908894673817855521140422459671992166720657388288810068000960330941769917780290308211114563 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G014082P08AtanDown * q11EdgeS005G014082P08AtanH0) + (((-q11EdgeS005G014082P08AtanDown) * q11EdgeS005G014082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P08AtanUp - q11EdgeS005G014082P08AtanDown)) = q11EdgeS005G014082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_09cb424d7242da87 : q11EdgeS005G014082P08AtanShifted.lo = N3.frac (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86decf2d13f2bb43 : q11EdgeS005G014082P08AtanShifted.hi = N3.frac (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanShifted_exact : atanS q11EdgeS005G014082P08AtanReduced = q11EdgeS005G014082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082P08AtanReduced q11EdgeS005G014082P08AtanRatio q11EdgeS005G014082P08AtanIndex q11EdgeS005G014082P08AtanSeries q11EdgeS005G014082P08AtanShifted
    q11EdgeS005G014082P08AtanIndex_exact q11EdgeS005G014082P08AtanRatio_exact q11EdgeS005G014082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P08AtanSeries.lo = N3.frac (-35402709465779188790209536709528226005307415133034677084311361770118981811854413640755490095854385038370831910072678263658698221663474138580772877073853) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_900939209959725e
  have hBridge9 : q11EdgeS005G014082P08AtanSeries.hi = N3.frac (-35402709463683799968711272516123281727767380198167727975956581908894673817855521140422459671992166720657388288810068000960330941769917780290308211114563) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_421607ef82554dc0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-35402709465779188790209536709528226005307415133034677084311361770118981811854413640755490095854385038370831910072678263658698221663474138580772877073853 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G014082P08AtanSeries.lo) = N3.frac (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-35402709463683799968711272516123281727767380198167727975956581908894673817855521140422459671992166720657388288810068000960330941769917780290308211114563 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G014082P08AtanSeries.hi) = N3.frac (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082P08AtanShifted.lo = N3.frac (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_09cb424d7242da87
  have hBridge21 : q11EdgeS005G014082P08AtanShifted.hi = N3.frac (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86decf2d13f2bb43
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G014082P08AtanSeries.lo) = q11EdgeS005G014082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G014082P08AtanSeries.hi) = q11EdgeS005G014082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d0c1400a5b802510 : q11EdgeS005G014082P08AtanPositive.lo = N3.frac (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30539486a6fe544e : q11EdgeS005G014082P08AtanPositive.hi = N3.frac (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P08AtanPositive_exact : atanP q11EdgeS005G014082P08AtanMagnitude = q11EdgeS005G014082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082P08AtanMagnitude q11EdgeS005G014082P08AtanReduced q11EdgeS005G014082P08AtanShifted q11EdgeS005G014082P08AtanPositive
    q11EdgeS005G014082P08AtanReduced_exact q11EdgeS005G014082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P08AtanMagnitude = N3.frac (119040838993677447001) (247518587368750000000) := by simp only [q11EdgeS005G014082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (119040838993677447001 : Int) * 1 ≤ (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P08AtanShifted.lo = N3.frac (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_09cb424d7242da87
  have hBridge10 : q11EdgeS005G014082P08AtanShifted.hi = N3.frac (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86decf2d13f2bb43
  have hBridge11 : q11EdgeS005G014082P08AtanPositive.lo = N3.frac (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0c1400a5b802510
  have hBridge12 : q11EdgeS005G014082P08AtanPositive.hi = N3.frac (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30539486a6fe544e
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G014082P08AtanShifted.lo = q11EdgeS005G014082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G014082P08AtanShifted.hi = q11EdgeS005G014082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G014082P08AtanValue_exact : atanI q11EdgeS005G014082P08AtanArgument = q11EdgeS005G014082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082P08AtanArgument q11EdgeS005G014082P08AtanMagnitude q11EdgeS005G014082P08AtanPositive q11EdgeS005G014082P08AtanValue
    q11EdgeS005G014082P08AtanMagnitude_exact q11EdgeS005G014082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P08AtanArgument = N3.frac (-119040838993677447001) (247518587368750000000) := by simp only [q11EdgeS005G014082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-119040838993677447001 : Int) * 1 < (0 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P08AtanPositive.lo = N3.frac (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0c1400a5b802510
  have hBridge10 : q11EdgeS005G014082P08AtanPositive.hi = N3.frac (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30539486a6fe544e
  have hBridge11 : (-q11EdgeS005G014082P08AtanPositive.hi) = N3.frac (-19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-492890405012 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (-19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32614408352223518132905404822534293647672199757233860013664917434158582695822415979433754121789754047270216485326122053029776225396137651426673189924043922334438916096 rfl
  have hInt14 : (-19699040315320508059436155452196836109446758198986503028882440490021528742881822236735616875498524168577879192502026621990862784917189232850413633203595962620307505929 : Int) * 1099511627776 < ((-492890405012 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11329080225583941261652109932476073928092051285373522952100934205317939171407691007540992257114932153009284799787553362071928169751843852205152115675956077665561083903 rfl
  have hBridge15 : (rdn (-q11EdgeS005G014082P08AtanPositive.hi)) = N3.frac (-492890405012) 1099511627776 := root129_rdn_cert (-492890405012 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G014082P08AtanPositive.lo) = N3.frac (-98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-492890405010 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 163072042002798564459823449954326379963517281922277763371243070764771704478861060229335151613910696200231123843101544098611040010601945956772739822915061099463817822207 rfl
  have hInt19 : (-98495201576402708446766294327238501072913816861969865163112705930419327182843021822223233504162041833746315708507282741973778303241329825150872935023600341069218246867 : Int) * 1099511627776 ≤ (-492890405010 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 56645400886238732512964123820725457915303973290759151457586187432610904857289474705538580280612734801166382582466832976897481965137961561386386705084938900536182177792 rfl
  have hBridge20 : (rup (-q11EdgeS005G014082P08AtanPositive.lo)) = N3.frac (-492890405010) 1099511627776 := root129_rup_cert (-492890405010 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G014082P08AtanValue.lo = N3.frac (-123222601253) (274877906944) := by simp only [q11EdgeS005G014082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G014082P08AtanValue.hi = N3.frac (-246445202505) (549755813888) := by simp only [q11EdgeS005G014082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-492890405012 : Int) * 274877906944 = (-123222601253 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G014082P08AtanPositive.hi)) = q11EdgeS005G014082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-492890405010 : Int) * 549755813888 = (-246445202505 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G014082P08AtanPositive.lo)) = q11EdgeS005G014082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G014082P08 : EV := ⟨⟨((-4302845607 : Rat) / 68719476736), ((-68845529665 : Rat) / 1099511627776)⟩, ⟨((103161665961 : Rat) / 549755813888), ((206323332007 : Rat) / 1099511627776)⟩, ⟨((-123222601253 : Rat) / 274877906944), ((-246445202505 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G014082P08AtU_exact : edge q11EdgeS005G014082P08U q11EdgeS005G014082Y = q11EdgeS005G014082P08 := by
  refine q11Edge082_exact q11EdgeS005G014082P08U q11EdgeS005G014082Y q11EdgeS005G014082P08LogArgument q11EdgeS005G014082P08AtanArgument q11EdgeS005G014082P08LogValue q11EdgeS005G014082P08AtanValue q11EdgeS005G014082P08
    q11EdgeS005G014082P08LogArgument_exact q11EdgeS005G014082P08AtanArgument_exact q11EdgeS005G014082P08LogValue_exact q11EdgeS005G014082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P08U = N3.frac (-119040838993677447001) (227664057987200005000) := by simp only [q11EdgeS005G014082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (227664057987200005000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-119040838993677447001 : Int) * 1 < (0 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G014082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082P08LogValue.lo = N3.frac (103161665961) (274877906944) := by simp only [q11EdgeS005G014082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082P08LogValue.hi = N3.frac (206323332007) (549755813888) := by simp only [q11EdgeS005G014082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (103161665961 : Int) * (549755813888 : Int) = (103161665961 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.lo) = N3.frac (103161665961) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (206323332007 : Int) * (1099511627776 : Int) = (206323332007 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.hi) = N3.frac (206323332007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082P08AtanValue.lo = N3.frac (-123222601253) (274877906944) := by simp only [q11EdgeS005G014082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082P08AtanValue.hi = N3.frac (-246445202505) (549755813888) := by simp only [q11EdgeS005G014082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((206323332007 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-893188295769 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.hi) - (1 : Rat)) = N3.frac (-893188295769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-119040838993677447001 : Int) * (-893188295769 : Int) * (250319278983595931670025338880000 : Int) = (106325884107674679852914010038769 : Int) * 227664057987200005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.hi) - (1 : Rat))) = N3.frac (106325884107674679852914010038769) (250319278983595931670025338880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (46014573342572781556989952 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (-123222601253 : Int) * (46014573342572781556989952 : Int) = (-22426385436798032149296875 : Int) * 45532811597440001 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082P08AtanValue.lo) = N3.frac (-22426385436798032149296875) (46014573342572781556989952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (46014573342572781556989952 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((106325884107674679852914010038769 : Int) * 46014573342572781556989952 + (-22426385436798032149296875 : Int) * 250319278983595931670025338880000) * (250319278983595931670025338880000 : Int) = (-15673652668506615039260989961231 : Int) * 250319278983595931670025338880000 * 46014573342572781556989952 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P08AtanValue.lo)) = N3.frac (-15673652668506615039260989961231) (250319278983595931670025338880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((103161665961 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-446594147927 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.lo) - (1 : Rat)) = N3.frac (-446594147927) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-119040838993677447001 : Int) * (-446594147927 : Int) * (125159639491797965835012669440000 : Int) = (53162942058896575583688296516927 : Int) * 227664057987200005000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.lo) - (1 : Rat))) = N3.frac (53162942058896575583688296516927) (125159639491797965835012669440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (-246445202505 : Int) * (1564495493647474572937658368 : Int) = (-762497104848039110733984375 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082P08AtanValue.hi) = N3.frac (-762497104848039110733984375) (1564495493647474572937658368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((53162942058896575583688296516927 : Int) * 1564495493647474572937658368 + (-762497104848039110733984375 : Int) * 125159639491797965835012669440000) * (125159639491797965835012669440000 : Int) = (-7836826328946553275030453483073 : Int) * 125159639491797965835012669440000 * 1564495493647474572937658368 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P08AtanValue.hi)) = N3.frac (-7836826328946553275030453483073) (125159639491797965835012669440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (250319278983595931670025338880000 : Nat) := by decide +kernel
  have hInt79 : (-68845529712 : Int) * 250319278983595931670025338880000 ≤ (-15673652668506615039260989961231 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-15673652668506615039260989961231 : Int) * 1099511627776 < ((-68845529712 : Int)+1) * 250319278983595931670025338880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P08AtanValue.lo))) = N3.frac (-68845529712) 1099511627776 := root129_rdn_cert (-68845529712 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (125159639491797965835012669440000 : Nat) := by decide +kernel
  have hInt83 : ((-68845529665 : Int)-1) * 125159639491797965835012669440000 < (-7836826328946553275030453483073 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-7836826328946553275030453483073 : Int) * 1099511627776 ≤ (-68845529665 : Int) * 125159639491797965835012669440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P08AtanValue.hi))) = N3.frac (-68845529665) 1099511627776 := root129_rup_cert (-68845529665 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082P08.g.lo = N3.frac (-4302845607) (68719476736) := by simp only [q11EdgeS005G014082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-68845529712 : Int) * 68719476736 = (-4302845607 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P08AtanValue.lo))) = q11EdgeS005G014082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082P08.g.hi = N3.frac (-68845529665) (1099511627776) := by simp only [q11EdgeS005G014082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-68845529665 : Int) * 1099511627776 = (-68845529665 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P08AtanValue.hi))) = q11EdgeS005G014082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082P08.l.lo = N3.frac (103161665961) (549755813888) := by simp only [q11EdgeS005G014082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (103161665961 : Int) * 549755813888 = (103161665961 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.lo) = q11EdgeS005G014082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082P08.l.hi = N3.frac (206323332007) (1099511627776) := by simp only [q11EdgeS005G014082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (206323332007 : Int) * 1099511627776 = (206323332007 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P08LogValue.hi) = q11EdgeS005G014082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082P08.a.lo = N3.frac (-123222601253) (274877906944) := by simp only [q11EdgeS005G014082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-123222601253 : Int) * 274877906944 = (-123222601253 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082P08AtanValue.lo = q11EdgeS005G014082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082P08.a.hi = N3.frac (-246445202505) (549755813888) := by simp only [q11EdgeS005G014082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-246445202505 : Int) * 549755813888 = (-246445202505 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082P08AtanValue.hi = q11EdgeS005G014082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082P08_exact : edge (q11EdgeS005G014082X - pinnedEdge 8) q11EdgeS005G014082Y = q11EdgeS005G014082P08 := by
  rw [q11EdgeS005G014082P08U_exact]
  exact q11EdgeS005G014082P08AtU_exact

end Li2Lean.P0.Q11Data
end
