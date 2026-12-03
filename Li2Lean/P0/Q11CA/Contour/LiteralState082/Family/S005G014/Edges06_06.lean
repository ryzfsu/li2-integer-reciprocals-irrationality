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

def q11EdgeS005G014082P06U : Rat := ((-62124824496877445751 : Rat) / 227664057987200005000)
def q11EdgeS005G014082P06LogArgument : Rat := ((65124944911789351029064604244037947954001 : Rat) / 51830923299199166392004419872000025000000)
def q11EdgeS005G014082P06AtanArgument : Rat := ((-62124824496877445751 : Rat) / 247518587368750000000)
theorem q11EdgeS005G014082P06U_exact : q11EdgeS005G014082X - pinnedEdge 6 = q11EdgeS005G014082P06U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 32 - (32 : Int) * 227664057987200005000) * (227664057987200005000 : Int) = (-62124824496877445751 : Int) * 227664057987200005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X - pinnedEdge 6) = N3.frac (-62124824496877445751) (227664057987200005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082P06U = N3.frac (-62124824496877445751) (227664057987200005000) := by simp only [q11EdgeS005G014082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-62124824496877445751 : Int) * 227664057987200005000 = (-62124824496877445751 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X - pinnedEdge 6) = q11EdgeS005G014082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082P06LogArgument_exact : q11EdgeS005G014082P06U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082P06LogArgument := by
  have hBridge1 : q11EdgeS005G014082P06U = N3.frac (-62124824496877445751) (227664057987200005000) := by simp only [q11EdgeS005G014082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-62124824496877445751 : Int) * (-62124824496877445751 : Int) * (51830923299199166392004419872000025000000 : Int) = (3859493818767823980588041744037947954001 : Int) * 227664057987200005000 * 227664057987200005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P06U * q11EdgeS005G014082P06U) = N3.frac (3859493818767823980588041744037947954001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06U ^ 2) = (q11EdgeS005G014082P06U * q11EdgeS005G014082P06U) := pow_two q11EdgeS005G014082P06U
  have hBridge8 : (q11EdgeS005G014082P06U ^ 2) = N3.frac (3859493818767823980588041744037947954001) (51830923299199166392004419872000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3859493818767823980588041744037947954001 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 51830923299199166392004419872000025000000) * (51830923299199166392004419872000025000000 : Int) = (65124944911789351029064604244037947954001 : Int) * 51830923299199166392004419872000025000000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082P06U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (65124944911789351029064604244037947954001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082P06LogArgument = N3.frac (65124944911789351029064604244037947954001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65124944911789351029064604244037947954001 : Int) * 51830923299199166392004419872000025000000 = (65124944911789351029064604244037947954001 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082P06U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082P06AtanArgument_exact : q11EdgeS005G014082P06U / q11EdgeS005G014082Y = q11EdgeS005G014082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G014082P06U = N3.frac (-62124824496877445751) (227664057987200005000) := by simp only [q11EdgeS005G014082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-62124824496877445751 : Int) * 45532811597440001 * (247518587368750000000 : Int) = (-62124824496877445751 : Int) * 227664057987200005000 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P06U / q11EdgeS005G014082Y) = N3.frac (-62124824496877445751) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082P06AtanArgument = N3.frac (-62124824496877445751) (247518587368750000000) := by simp only [q11EdgeS005G014082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-62124824496877445751 : Int) * 247518587368750000000 = (-62124824496877445751 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P06U / q11EdgeS005G014082Y) = q11EdgeS005G014082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082P06LogK : Int := 0
def q11EdgeS005G014082P06LogDown : Rat := ((172690426947 : Rat) / 137438953472)
def q11EdgeS005G014082P06LogUp : Rat := ((1381523415577 : Rat) / 1099511627776)
def q11EdgeS005G014082P06LogY : Rat := ((35251473475 : Rat) / 310129380419)
theorem q11EdgeS005G014082P06LogK_exact : logRed q11EdgeS005G014082P06LogArgument = q11EdgeS005G014082P06LogK := by
  have hBridge1 : q11EdgeS005G014082P06LogArgument = N3.frac (65124944911789351029064604244037947954001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830923299199166392004419872000025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (14659097623571212786581467714009343046001 : Int) * 65124944911789351029064604244037947954001 + (-18418983580143322715649922466540093355007 : Int) * 51830923299199166392004419872000025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082P06LogArgument.num = (65124944911789351029064604244037947954001 : Int) ∧ q11EdgeS005G014082P06LogArgument.den = (51830923299199166392004419872000025000000 : Nat) := N3.canonical hInt2 (14659097623571212786581467714009343046001) (-18418983580143322715649922466540093355007) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 65124944911789351029064604244037947954001 := by decide +kernel
  have hInt6 : (65124944911789351029064604244037947954001 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 65124944911789351029064604244037947954001 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (65124944911789351029064604244037947954001 : Int) * 1 * (51830923299199166392004419872000025000000 : Int) = (65124944911789351029064604244037947954001 : Int) * 51830923299199166392004419872000025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P06LogArgument / pow2z (0 : Int)) = N3.frac (65124944911789351029064604244037947954001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (65124944911789351029064604244037947954001 : Int) * 3 ≤ (4 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G014082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 51830923299199166392004419872000025000000 ≤ (65124944911789351029064604244037947954001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G014082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 65124944911789351029064604244037947954001 : Int) - (Nat.log2 51830923299199166392004419872000025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G014082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G014082P06LogDown_exact : rdn (q11EdgeS005G014082P06LogArgument / pow2z q11EdgeS005G014082P06LogK) = q11EdgeS005G014082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G014082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P06LogArgument = N3.frac (65124944911789351029064604244037947954001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65124944911789351029064604244037947954001 : Int) * 1 * (51830923299199166392004419872000025000000 : Int) = (65124944911789351029064604244037947954001 : Int) * 51830923299199166392004419872000025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P06LogArgument / pow2z q11EdgeS005G014082P06LogK) = N3.frac (65124944911789351029064604244037947954001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51830923299199166392004419872000025000000 : Nat) := by decide +kernel
  have hInt17 : (1381523415576 : Int) * 51830923299199166392004419872000025000000 ≤ (65124944911789351029064604244037947954001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (65124944911789351029064604244037947954001 : Int) * 1099511627776 < ((1381523415576 : Int)+1) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082P06LogArgument / pow2z q11EdgeS005G014082P06LogK)) = N3.frac (1381523415576) 1099511627776 := root129_rdn_cert (1381523415576 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P06LogDown = N3.frac (172690426947) (137438953472) := by simp only [q11EdgeS005G014082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1381523415576 : Int) * 137438953472 = (172690426947 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082P06LogArgument / pow2z q11EdgeS005G014082P06LogK)) = q11EdgeS005G014082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P06LogUp_exact : rup (q11EdgeS005G014082P06LogArgument / pow2z q11EdgeS005G014082P06LogK) = q11EdgeS005G014082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G014082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P06LogArgument = N3.frac (65124944911789351029064604244037947954001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65124944911789351029064604244037947954001 : Int) * 1 * (51830923299199166392004419872000025000000 : Int) = (65124944911789351029064604244037947954001 : Int) * 51830923299199166392004419872000025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P06LogArgument / pow2z q11EdgeS005G014082P06LogK) = N3.frac (65124944911789351029064604244037947954001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51830923299199166392004419872000025000000 : Nat) := by decide +kernel
  have hInt17 : ((1381523415577 : Int)-1) * 51830923299199166392004419872000025000000 < (65124944911789351029064604244037947954001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (65124944911789351029064604244037947954001 : Int) * 1099511627776 ≤ (1381523415577 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082P06LogArgument / pow2z q11EdgeS005G014082P06LogK)) = N3.frac (1381523415577) 1099511627776 := root129_rup_cert (1381523415577 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P06LogUp = N3.frac (1381523415577) (1099511627776) := by simp only [q11EdgeS005G014082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1381523415577 : Int) * 1099511627776 = (1381523415577 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082P06LogArgument / pow2z q11EdgeS005G014082P06LogK)) = q11EdgeS005G014082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P06LogY_exact : logCoordinate q11EdgeS005G014082P06LogDown = q11EdgeS005G014082P06LogY := by
  have hBridge1 : q11EdgeS005G014082P06LogDown = N3.frac (172690426947) (137438953472) := by simp only [q11EdgeS005G014082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((172690426947 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (35251473475 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082P06LogDown - (1 : Rat)) = N3.frac (35251473475) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((172690426947 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (310129380419 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P06LogDown + (1 : Rat)) = N3.frac (310129380419) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35251473475 : Int) * 137438953472 * (310129380419 : Int) = (35251473475 : Int) * 137438953472 * (310129380419 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082P06LogDown - (1 : Rat)) / (q11EdgeS005G014082P06LogDown + (1 : Rat))) = N3.frac (35251473475) (310129380419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082P06LogDown = ((q11EdgeS005G014082P06LogDown - (1 : Rat)) / (q11EdgeS005G014082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082P06LogDown = N3.frac (35251473475) (310129380419) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35251473475 : Int) * 310129380419 = (35251473475 : Int) * 310129380419 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082P06LogDown = q11EdgeS005G014082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082P06LogH0 : Rat := ((5728531342305166091479521567897137992687230227771653674813404116583616095182133759958455775013722571639457167930613468 : Rat) / 5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093)
def q11EdgeS005G014082P06LogH1 : Rat := ((19922330097745824134341500986121382326509514521742080582733410178256972972567566199520171167271 : Rat) / 59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813)
def q11EdgeS005G014082P06LogH2 : Rat := ((622329840035029854566736743312933827499136067106120985115024803193434208 : Rat) / 3082909017175413920799337785262459854263875657708327466325744565299061665)
def q11EdgeS005G014082P06LogH3 : Rat := ((925113398491104155966126695776297910482063134879 : Rat) / 6410691539968542820884422518547573177288053891653)
def q11EdgeS005G014082P06LogH4 : Rat := ((1069166556029228683951796 : Rat) / 9521843027308209240940539)
def q11EdgeS005G014082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P06LogP1 : Rat := ((1242666382158628575625 : Rat) / 96180232599072820615561)
def q11EdgeS005G014082P06LogP2 : Rat := ((1544219737347214720332627302504816344140625 : Rat) / 9250637142811750102286323980588128682955344721)
def q11EdgeS005G014082P06LogP3 : Rat := ((1918949954267210971680288093705477059158022379341997158447265625 : Rat) / 889728432085256542799231684058429972370526885341508648290258171803481)
def q11EdgeS005G014082P06LogP4 : Rat := ((2384614597212700817349714633201678463882045990567302101368838745999005932769775390625 : Rat) / 85574287547968339457123273695509517842621408785608539332291583357292207548147458979942567841)
def q11EdgeS005G014082P06LogP5 : Rat := ((2963280394360962226114846537788645372804621353940722393303445410071209931109685502401799450016021728515625 : Rat) / 8230554880863535831169342923244650449278434255267725440450089666306517397815823457793492119116834663701608622773801)
def q11EdgeS005G014082P06LogP6 : Rat := ((3682368926982131079699769983632069510059035563567703135745849309800963391259082189619780219728709526600847859442234039306640625 : Rat) / 791616682860888964292271272214129815316152233007295904670910211729197051929964200411513635506233198010380549904736842306075092632083717361)
theorem q11EdgeS005G014082P06LogH6_exact : hsum (q11EdgeS005G014082P06LogY ^ 2) 6 0 = q11EdgeS005G014082P06LogH6 := by
  have hBridge1 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge8 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082P06LogH5_exact : hsum (q11EdgeS005G014082P06LogY ^ 2) 5 1 = q11EdgeS005G014082P06LogH5 := by
  have hBridge1 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge8 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1242666382158628575625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 96180232599072820615561 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH6)) = q11EdgeS005G014082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P06LogY ^ 2) 5 0 q11EdgeS005G014082P06LogH6 q11EdgeS005G014082P06LogH5 q11EdgeS005G014082P06LogH6_exact hBridge32
theorem q11EdgeS005G014082P06LogH4_exact : hsum (q11EdgeS005G014082P06LogY ^ 2) 4 2 = q11EdgeS005G014082P06LogH4 := by
  have hBridge1 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge8 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P06LogH4 = N3.frac (1069166556029228683951796) (9521843027308209240940539) := by simp only [q11EdgeS005G014082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1057982558589801026771171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1242666382158628575625 : Int) * (1 : Int) * (1057982558589801026771171 : Int) = (1242666382158628575625 : Int) * 96180232599072820615561 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH5) = N3.frac (1242666382158628575625) (1057982558589801026771171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1057982558589801026771171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9521843027308209240940539 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1057982558589801026771171 + (1242666382158628575625 : Int) * 9) * (9521843027308209240940539 : Int) = (1069166556029228683951796 : Int) * 9 * 1057982558589801026771171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH5)) = N3.frac (1069166556029228683951796) (9521843027308209240940539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9521843027308209240940539 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9521843027308209240940539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1069166556029228683951796 : Int) * 9521843027308209240940539 = (1069166556029228683951796 : Int) * 9521843027308209240940539 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH5)) = q11EdgeS005G014082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P06LogY ^ 2) 4 1 q11EdgeS005G014082P06LogH5 q11EdgeS005G014082P06LogH4 q11EdgeS005G014082P06LogH5_exact hBridge32
theorem q11EdgeS005G014082P06LogH3_exact : hsum (q11EdgeS005G014082P06LogY ^ 2) 3 3 = q11EdgeS005G014082P06LogH3 := by
  have hBridge1 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge8 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P06LogH3 = N3.frac (925113398491104155966126695776297910482063134879) (6410691539968542820884422518547573177288053891653) := by simp only [q11EdgeS005G014082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P06LogH4 = N3.frac (1069166556029228683951796) (9521843027308209240940539) := by simp only [q11EdgeS005G014082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9521843027308209240940539 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (915813077138363260126346074078224739612579127379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1242666382158628575625 : Int) * (1069166556029228683951796 : Int) * (915813077138363260126346074078224739612579127379 : Int) = (1328617336105842262825803099724738695640572500 : Int) * 96180232599072820615561 * 9521843027308209240940539 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH4) = N3.frac (1328617336105842262825803099724738695640572500) (915813077138363260126346074078224739612579127379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (915813077138363260126346074078224739612579127379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6410691539968542820884422518547573177288053891653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 915813077138363260126346074078224739612579127379 + (1328617336105842262825803099724738695640572500 : Int) * 7) * (6410691539968542820884422518547573177288053891653 : Int) = (925113398491104155966126695776297910482063134879 : Int) * 7 * 915813077138363260126346074078224739612579127379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH4)) = N3.frac (925113398491104155966126695776297910482063134879) (6410691539968542820884422518547573177288053891653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6410691539968542820884422518547573177288053891653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6410691539968542820884422518547573177288053891653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (925113398491104155966126695776297910482063134879 : Int) * 6410691539968542820884422518547573177288053891653 = (925113398491104155966126695776297910482063134879 : Int) * 6410691539968542820884422518547573177288053891653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH4)) = q11EdgeS005G014082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P06LogY ^ 2) 3 2 q11EdgeS005G014082P06LogH4 q11EdgeS005G014082P06LogH3 q11EdgeS005G014082P06LogH4_exact hBridge32
theorem q11EdgeS005G014082P06LogH2_exact : hsum (q11EdgeS005G014082P06LogY ^ 2) 2 4 = q11EdgeS005G014082P06LogH2 := by
  have hBridge1 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge8 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P06LogH2 = N3.frac (622329840035029854566736743312933827499136067106120985115024803193434208) (3082909017175413920799337785262459854263875657708327466325744565299061665) := by simp only [q11EdgeS005G014082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P06LogH3 = N3.frac (925113398491104155966126695776297910482063134879) (6410691539968542820884422518547573177288053891653) := by simp only [q11EdgeS005G014082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6410691539968542820884422518547573177288053891653 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (616581803435082784159867557052491970852775131541665493265148913059812333 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1242666382158628575625 : Int) * (925113398491104155966126695776297910482063134879 : Int) * (616581803435082784159867557052491970852775131541665493265148913059812333 : Int) = (1149607319989414081373837252088371329272187112891098369975178026724375 : Int) * 96180232599072820615561 * 6410691539968542820884422518547573177288053891653 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH3) = N3.frac (1149607319989414081373837252088371329272187112891098369975178026724375) (616581803435082784159867557052491970852775131541665493265148913059812333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (616581803435082784159867557052491970852775131541665493265148913059812333 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3082909017175413920799337785262459854263875657708327466325744565299061665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 616581803435082784159867557052491970852775131541665493265148913059812333 + (1149607319989414081373837252088371329272187112891098369975178026724375 : Int) * 5) * (3082909017175413920799337785262459854263875657708327466325744565299061665 : Int) = (622329840035029854566736743312933827499136067106120985115024803193434208 : Int) * 5 * 616581803435082784159867557052491970852775131541665493265148913059812333 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH3)) = N3.frac (622329840035029854566736743312933827499136067106120985115024803193434208) (3082909017175413920799337785262459854263875657708327466325744565299061665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3082909017175413920799337785262459854263875657708327466325744565299061665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3082909017175413920799337785262459854263875657708327466325744565299061665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (622329840035029854566736743312933827499136067106120985115024803193434208 : Int) * 3082909017175413920799337785262459854263875657708327466325744565299061665 = (622329840035029854566736743312933827499136067106120985115024803193434208 : Int) * 3082909017175413920799337785262459854263875657708327466325744565299061665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH3)) = q11EdgeS005G014082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P06LogY ^ 2) 2 3 q11EdgeS005G014082P06LogH3 q11EdgeS005G014082P06LogH2 q11EdgeS005G014082P06LogH3_exact hBridge32
theorem q11EdgeS005G014082P06LogH1_exact : hsum (q11EdgeS005G014082P06LogY ^ 2) 1 5 = q11EdgeS005G014082P06LogH1 := by
  have hBridge1 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge8 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P06LogH1 = N3.frac (19922330097745824134341500986121382326509514521742080582733410178256972972567566199520171167271) (59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813) := by simp only [q11EdgeS005G014082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P06LogH2 = N3.frac (622329840035029854566736743312933827499136067106120985115024803193434208) (3082909017175413920799337785262459854263875657708327466325744565299061665) := by simp only [q11EdgeS005G014082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3082909017175413920799337785262459854263875657708327466325744565299061665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1242666382158628575625 : Int) * (622329840035029854566736743312933827499136067106120985115024803193434208 : Int) * (59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 : Int) = (154669674165137719746024762458683704863969092266507996974054422722473028945503175153437996000 : Int) * 96180232599072820615561 * 3082909017175413920799337785262459854263875657708327466325744565299061665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH2) = N3.frac (154669674165137719746024762458683704863969092266507996974054422722473028945503175153437996000) (59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 + (154669674165137719746024762458683704863969092266507996974054422722473028945503175153437996000 : Int) * 3) * (59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 : Int) = (19922330097745824134341500986121382326509514521742080582733410178256972972567566199520171167271 : Int) * 3 * 59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH2)) = N3.frac (19922330097745824134341500986121382326509514521742080582733410178256972972567566199520171167271) (59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19922330097745824134341500986121382326509514521742080582733410178256972972567566199520171167271 : Int) * 59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 = (19922330097745824134341500986121382326509514521742080582733410178256972972567566199520171167271 : Int) * 59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH2)) = q11EdgeS005G014082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P06LogY ^ 2) 1 4 q11EdgeS005G014082P06LogH2 q11EdgeS005G014082P06LogH1 q11EdgeS005G014082P06LogH2_exact hBridge32
theorem q11EdgeS005G014082P06LogH0_exact : hsum (q11EdgeS005G014082P06LogY ^ 2) 0 6 = q11EdgeS005G014082P06LogH0 := by
  have hBridge1 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge8 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P06LogH0 = N3.frac (5728531342305166091479521567897137992687230227771653674813404116583616095182133759958455775013722571639457167930613468) (5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093) := by simp only [q11EdgeS005G014082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P06LogH1 = N3.frac (19922330097745824134341500986121382326509514521742080582733410178256972972567566199520171167271) (59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813) := by simp only [q11EdgeS005G014082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1242666382158628575625 : Int) * (19922330097745824134341500986121382326509514521742080582733410178256972972567566199520171167271 : Int) * (5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 : Int) = (24756809866735760479166922088595231337275288871119944581491977833199538495768103707565736465756149694242392348369375 : Int) * 96180232599072820615561 * 59302981270742059243786428670988095864936636288426717757278067266603499830866189073100199513813 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH1) = N3.frac (24756809866735760479166922088595231337275288871119944581491977833199538495768103707565736465756149694242392348369375) (5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 + (24756809866735760479166922088595231337275288871119944581491977833199538495768103707565736465756149694242392348369375 : Int) * 1) * (5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 : Int) = (5728531342305166091479521567897137992687230227771653674813404116583616095182133759958455775013722571639457167930613468 : Int) * 1 * 5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH1)) = N3.frac (5728531342305166091479521567897137992687230227771653674813404116583616095182133759958455775013722571639457167930613468) (5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5728531342305166091479521567897137992687230227771653674813404116583616095182133759958455775013722571639457167930613468 : Int) * 5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 = (5728531342305166091479521567897137992687230227771653674813404116583616095182133759958455775013722571639457167930613468 : Int) * 5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P06LogY ^ 2) * q11EdgeS005G014082P06LogH1)) = q11EdgeS005G014082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P06LogY ^ 2) 0 5 q11EdgeS005G014082P06LogH1 q11EdgeS005G014082P06LogH0 q11EdgeS005G014082P06LogH1_exact hBridge32
theorem q11EdgeS005G014082P06LogP0_exact : (q11EdgeS005G014082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P06LogP0 := by
  have hBridge1 : q11EdgeS005G014082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082P06LogP1_exact : (q11EdgeS005G014082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P06LogP1 := by
  have hBridge1 : q11EdgeS005G014082P06LogP1 = N3.frac (1242666382158628575625) (96180232599072820615561) := by simp only [q11EdgeS005G014082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge10 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1242666382158628575625 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 1 * 96180232599072820615561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P06LogP0 * (q11EdgeS005G014082P06LogY ^ 2)) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1242666382158628575625 : Int) * 96180232599072820615561 = (1242666382158628575625 : Int) * 96180232599072820615561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P06LogP0 * (q11EdgeS005G014082P06LogY ^ 2)) = q11EdgeS005G014082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P06LogY ^ 2) 0 q11EdgeS005G014082P06LogP0 q11EdgeS005G014082P06LogP1 q11EdgeS005G014082P06LogP0_exact hBridge19
theorem q11EdgeS005G014082P06LogP2_exact : (q11EdgeS005G014082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P06LogP2 := by
  have hBridge1 : q11EdgeS005G014082P06LogP2 = N3.frac (1544219737347214720332627302504816344140625) (9250637142811750102286323980588128682955344721) := by simp only [q11EdgeS005G014082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P06LogP1 = N3.frac (1242666382158628575625) (96180232599072820615561) := by simp only [q11EdgeS005G014082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge10 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge9.trans hBridge8
  have hInt11 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9250637142811750102286323980588128682955344721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1242666382158628575625 : Int) * (1242666382158628575625 : Int) * (9250637142811750102286323980588128682955344721 : Int) = (1544219737347214720332627302504816344140625 : Int) * 96180232599072820615561 * 96180232599072820615561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P06LogP1 * (q11EdgeS005G014082P06LogY ^ 2)) = N3.frac (1544219737347214720332627302504816344140625) (9250637142811750102286323980588128682955344721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9250637142811750102286323980588128682955344721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9250637142811750102286323980588128682955344721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1544219737347214720332627302504816344140625 : Int) * 9250637142811750102286323980588128682955344721 = (1544219737347214720332627302504816344140625 : Int) * 9250637142811750102286323980588128682955344721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P06LogP1 * (q11EdgeS005G014082P06LogY ^ 2)) = q11EdgeS005G014082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P06LogY ^ 2) 1 q11EdgeS005G014082P06LogP1 q11EdgeS005G014082P06LogP2 q11EdgeS005G014082P06LogP1_exact hBridge19
theorem q11EdgeS005G014082P06LogP3_exact : (q11EdgeS005G014082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P06LogP3 := by
  have hBridge1 : q11EdgeS005G014082P06LogP3 = N3.frac (1918949954267210971680288093705477059158022379341997158447265625) (889728432085256542799231684058429972370526885341508648290258171803481) := by simp only [q11EdgeS005G014082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P06LogP2 = N3.frac (1544219737347214720332627302504816344140625) (9250637142811750102286323980588128682955344721) := by simp only [q11EdgeS005G014082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge10 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge9.trans hBridge8
  have hInt11 : (9250637142811750102286323980588128682955344721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (889728432085256542799231684058429972370526885341508648290258171803481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1544219737347214720332627302504816344140625 : Int) * (1242666382158628575625 : Int) * (889728432085256542799231684058429972370526885341508648290258171803481 : Int) = (1918949954267210971680288093705477059158022379341997158447265625 : Int) * 9250637142811750102286323980588128682955344721 * 96180232599072820615561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P06LogP2 * (q11EdgeS005G014082P06LogY ^ 2)) = N3.frac (1918949954267210971680288093705477059158022379341997158447265625) (889728432085256542799231684058429972370526885341508648290258171803481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (889728432085256542799231684058429972370526885341508648290258171803481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (889728432085256542799231684058429972370526885341508648290258171803481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1918949954267210971680288093705477059158022379341997158447265625 : Int) * 889728432085256542799231684058429972370526885341508648290258171803481 = (1918949954267210971680288093705477059158022379341997158447265625 : Int) * 889728432085256542799231684058429972370526885341508648290258171803481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P06LogP2 * (q11EdgeS005G014082P06LogY ^ 2)) = q11EdgeS005G014082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P06LogY ^ 2) 2 q11EdgeS005G014082P06LogP2 q11EdgeS005G014082P06LogP3 q11EdgeS005G014082P06LogP2_exact hBridge19
theorem q11EdgeS005G014082P06LogP4_exact : (q11EdgeS005G014082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P06LogP4 := by
  have hBridge1 : q11EdgeS005G014082P06LogP4 = N3.frac (2384614597212700817349714633201678463882045990567302101368838745999005932769775390625) (85574287547968339457123273695509517842621408785608539332291583357292207548147458979942567841) := by simp only [q11EdgeS005G014082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P06LogP3 = N3.frac (1918949954267210971680288093705477059158022379341997158447265625) (889728432085256542799231684058429972370526885341508648290258171803481) := by simp only [q11EdgeS005G014082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge10 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge9.trans hBridge8
  have hInt11 : (889728432085256542799231684058429972370526885341508648290258171803481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (85574287547968339457123273695509517842621408785608539332291583357292207548147458979942567841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1918949954267210971680288093705477059158022379341997158447265625 : Int) * (1242666382158628575625 : Int) * (85574287547968339457123273695509517842621408785608539332291583357292207548147458979942567841 : Int) = (2384614597212700817349714633201678463882045990567302101368838745999005932769775390625 : Int) * 889728432085256542799231684058429972370526885341508648290258171803481 * 96180232599072820615561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P06LogP3 * (q11EdgeS005G014082P06LogY ^ 2)) = N3.frac (2384614597212700817349714633201678463882045990567302101368838745999005932769775390625) (85574287547968339457123273695509517842621408785608539332291583357292207548147458979942567841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85574287547968339457123273695509517842621408785608539332291583357292207548147458979942567841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (85574287547968339457123273695509517842621408785608539332291583357292207548147458979942567841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2384614597212700817349714633201678463882045990567302101368838745999005932769775390625 : Int) * 85574287547968339457123273695509517842621408785608539332291583357292207548147458979942567841 = (2384614597212700817349714633201678463882045990567302101368838745999005932769775390625 : Int) * 85574287547968339457123273695509517842621408785608539332291583357292207548147458979942567841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P06LogP3 * (q11EdgeS005G014082P06LogY ^ 2)) = q11EdgeS005G014082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P06LogY ^ 2) 3 q11EdgeS005G014082P06LogP3 q11EdgeS005G014082P06LogP4 q11EdgeS005G014082P06LogP3_exact hBridge19
theorem q11EdgeS005G014082P06LogP5_exact : (q11EdgeS005G014082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P06LogP5 := by
  have hBridge1 : q11EdgeS005G014082P06LogP5 = N3.frac (2963280394360962226114846537788645372804621353940722393303445410071209931109685502401799450016021728515625) (8230554880863535831169342923244650449278434255267725440450089666306517397815823457793492119116834663701608622773801) := by simp only [q11EdgeS005G014082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P06LogP4 = N3.frac (2384614597212700817349714633201678463882045990567302101368838745999005932769775390625) (85574287547968339457123273695509517842621408785608539332291583357292207548147458979942567841) := by simp only [q11EdgeS005G014082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge10 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge9.trans hBridge8
  have hInt11 : (85574287547968339457123273695509517842621408785608539332291583357292207548147458979942567841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8230554880863535831169342923244650449278434255267725440450089666306517397815823457793492119116834663701608622773801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2384614597212700817349714633201678463882045990567302101368838745999005932769775390625 : Int) * (1242666382158628575625 : Int) * (8230554880863535831169342923244650449278434255267725440450089666306517397815823457793492119116834663701608622773801 : Int) = (2963280394360962226114846537788645372804621353940722393303445410071209931109685502401799450016021728515625 : Int) * 85574287547968339457123273695509517842621408785608539332291583357292207548147458979942567841 * 96180232599072820615561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P06LogP4 * (q11EdgeS005G014082P06LogY ^ 2)) = N3.frac (2963280394360962226114846537788645372804621353940722393303445410071209931109685502401799450016021728515625) (8230554880863535831169342923244650449278434255267725440450089666306517397815823457793492119116834663701608622773801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8230554880863535831169342923244650449278434255267725440450089666306517397815823457793492119116834663701608622773801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8230554880863535831169342923244650449278434255267725440450089666306517397815823457793492119116834663701608622773801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2963280394360962226114846537788645372804621353940722393303445410071209931109685502401799450016021728515625 : Int) * 8230554880863535831169342923244650449278434255267725440450089666306517397815823457793492119116834663701608622773801 = (2963280394360962226114846537788645372804621353940722393303445410071209931109685502401799450016021728515625 : Int) * 8230554880863535831169342923244650449278434255267725440450089666306517397815823457793492119116834663701608622773801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P06LogP4 * (q11EdgeS005G014082P06LogY ^ 2)) = q11EdgeS005G014082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P06LogY ^ 2) 4 q11EdgeS005G014082P06LogP4 q11EdgeS005G014082P06LogP5 q11EdgeS005G014082P06LogP4_exact hBridge19
theorem q11EdgeS005G014082P06LogP6_exact : (q11EdgeS005G014082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P06LogP6 := by
  have hBridge1 : q11EdgeS005G014082P06LogP6 = N3.frac (3682368926982131079699769983632069510059035563567703135745849309800963391259082189619780219728709526600847859442234039306640625) (791616682860888964292271272214129815316152233007295904670910211729197051929964200411513635506233198010380549904736842306075092632083717361) := by simp only [q11EdgeS005G014082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P06LogP5 = N3.frac (2963280394360962226114846537788645372804621353940722393303445410071209931109685502401799450016021728515625) (8230554880863535831169342923244650449278434255267725440450089666306517397815823457793492119116834663701608622773801) := by simp only [q11EdgeS005G014082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge10 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge9.trans hBridge8
  have hInt11 : (8230554880863535831169342923244650449278434255267725440450089666306517397815823457793492119116834663701608622773801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (791616682860888964292271272214129815316152233007295904670910211729197051929964200411513635506233198010380549904736842306075092632083717361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2963280394360962226114846537788645372804621353940722393303445410071209931109685502401799450016021728515625 : Int) * (1242666382158628575625 : Int) * (791616682860888964292271272214129815316152233007295904670910211729197051929964200411513635506233198010380549904736842306075092632083717361 : Int) = (3682368926982131079699769983632069510059035563567703135745849309800963391259082189619780219728709526600847859442234039306640625 : Int) * 8230554880863535831169342923244650449278434255267725440450089666306517397815823457793492119116834663701608622773801 * 96180232599072820615561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P06LogP5 * (q11EdgeS005G014082P06LogY ^ 2)) = N3.frac (3682368926982131079699769983632069510059035563567703135745849309800963391259082189619780219728709526600847859442234039306640625) (791616682860888964292271272214129815316152233007295904670910211729197051929964200411513635506233198010380549904736842306075092632083717361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (791616682860888964292271272214129815316152233007295904670910211729197051929964200411513635506233198010380549904736842306075092632083717361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (791616682860888964292271272214129815316152233007295904670910211729197051929964200411513635506233198010380549904736842306075092632083717361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3682368926982131079699769983632069510059035563567703135745849309800963391259082189619780219728709526600847859442234039306640625 : Int) * 791616682860888964292271272214129815316152233007295904670910211729197051929964200411513635506233198010380549904736842306075092632083717361 = (3682368926982131079699769983632069510059035563567703135745849309800963391259082189619780219728709526600847859442234039306640625 : Int) * 791616682860888964292271272214129815316152233007295904670910211729197051929964200411513635506233198010380549904736842306075092632083717361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P06LogP5 * (q11EdgeS005G014082P06LogY ^ 2)) = q11EdgeS005G014082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P06LogY ^ 2) 5 q11EdgeS005G014082P06LogP5 q11EdgeS005G014082P06LogP6 q11EdgeS005G014082P06LogP5_exact hBridge19
def q11EdgeS005G014082P06LogPositive : QI := ⟨((251041273475 : Rat) / 1099511627776), ((31380159185 : Rat) / 137438953472)⟩
theorem q11EdgeS005G014082P06LogPositive_exact : logPos q11EdgeS005G014082P06LogArgument q11EdgeS005G014082P06LogK = q11EdgeS005G014082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082P06LogArgument q11EdgeS005G014082P06LogK q11EdgeS005G014082P06LogDown q11EdgeS005G014082P06LogUp q11EdgeS005G014082P06LogY q11EdgeS005G014082P06LogH0 q11EdgeS005G014082P06LogP6 q11EdgeS005G014082P06LogPositive
    q11EdgeS005G014082P06LogDown_exact q11EdgeS005G014082P06LogUp_exact q11EdgeS005G014082P06LogY_exact q11EdgeS005G014082P06LogH0_exact q11EdgeS005G014082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P06LogDown = N3.frac (172690426947) (137438953472) := by simp only [q11EdgeS005G014082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P06LogUp = N3.frac (1381523415577) (1099511627776) := by simp only [q11EdgeS005G014082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P06LogY = N3.frac (35251473475) (310129380419) := by simp only [q11EdgeS005G014082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082P06LogH0 = N3.frac (5728531342305166091479521567897137992687230227771653674813404116583616095182133759958455775013722571639457167930613468) (5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093) := by simp only [q11EdgeS005G014082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P06LogP6 = N3.frac (3682368926982131079699769983632069510059035563567703135745849309800963391259082189619780219728709526600847859442234039306640625) (791616682860888964292271272214129815316152233007295904670910211729197051929964200411513635506233198010380549904736842306075092632083717361) := by simp only [q11EdgeS005G014082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (172690426947 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (310129380419 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 310129380419 ≤ (35251473475 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G014082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35251473475 : Int) * (5728531342305166091479521567897137992687230227771653674813404116583616095182133759958455775013722571639457167930613468 : Int) * (1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967 : Int) = (201939170663976707829259778056416371477628640345510657874570990790203150398896063533077520854856808995157111618704641307679761300 : Int) * 310129380419 * 5703774532438430331000354645808542761349954938900533730231912138750416556686365656250890038547966421945214775582244093 := by decide +kernel
  have hBridge21 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogH0) = N3.frac (201939170663976707829259778056416371477628640345510657874570990790203150398896063533077520854856808995157111618704641307679761300) (1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (201939170663976707829259778056416371477628640345510657874570990790203150398896063533077520854856808995157111618704641307679761300 : Int) * (1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967 : Int) = (403878341327953415658519556112832742955257280691021315749141981580406300797792127066155041709713617990314223237409282615359522600 : Int) * 1 * 1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogH0)) = N3.frac (403878341327953415658519556112832742955257280691021315749141981580406300797792127066155041709713617990314223237409282615359522600) (1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (791616682860888964292271272214129815316152233007295904670910211729197051929964200411513635506233198010380549904736842306075092632083717361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (245503591384991510863516704482040969921233188625636000022185472056355988327401165654473468613518301111488263472364546377625575637676155186105243754259 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35251473475 : Int) * (3682368926982131079699769983632069510059035563567703135745849309800963391259082189619780219728709526600847859442234039306640625 : Int) * (245503591384991510863516704482040969921233188625636000022185472056355988327401165654473468613518301111488263472364546377625575637676155186105243754259 : Int) = (129808930554674805555009552541607082493202337853188563456419131285795718516415582660226602751096275572949595229638441531360149383544921875 : Int) * 310129380419 * 791616682860888964292271272214129815316152233007295904670910211729197051929964200411513635506233198010380549904736842306075092632083717361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogP6) = N3.frac (129808930554674805555009552541607082493202337853188563456419131285795718516415582660226602751096275572949595229638441531360149383544921875) (245503591384991510863516704482040969921233188625636000022185472056355988327401165654473468613518301111488263472364546377625575637676155186105243754259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (310129380419 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (35251473475 : Int) * (35251473475 : Int) * (96180232599072820615561 : Int) = (1242666382158628575625 : Int) * 310129380419 * 310129380419 := by decide +kernel
  have hBridge36 : (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) = N3.frac (1242666382158628575625) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G014082P06LogY ^ 2) = (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogY) := pow_two q11EdgeS005G014082P06LogY
  have hBridge38 : (q11EdgeS005G014082P06LogY ^ 2) = N3.frac (1242666382158628575625) (96180232599072820615561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 96180232599072820615561 - (1242666382158628575625 : Int) * 1) * (96180232599072820615561 : Int) = (94937566216914192039936 : Int) * 1 * 96180232599072820615561 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G014082P06LogY ^ 2)) = N3.frac (94937566216914192039936) (96180232599072820615561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (245503591384991510863516704482040969921233188625636000022185472056355988327401165654473468613518301111488263472364546377625575637676155186105243754259 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (96180232599072820615561 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (242331639607903807883540197418370711252716046676536690428989830181025622691670938400555981919560795154773445293773223587580906997484171111064754192384 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (94937566216914192039936 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (129808930554674805555009552541607082493202337853188563456419131285795718516415582660226602751096275572949595229638441531360149383544921875 : Int) * 96180232599072820615561 * (242331639607903807883540197418370711252716046676536690428989830181025622691670938400555981919560795154773445293773223587580906997484171111064754192384 : Int) = (129808930554674805555009552541607082493202337853188563456419131285795718516415582660226602751096275572949595229638441531360149383544921875 : Int) * 245503591384991510863516704482040969921233188625636000022185472056355988327401165654473468613518301111488263472364546377625575637676155186105243754259 * (94937566216914192039936 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogP6) / ((1 : Rat) - (q11EdgeS005G014082P06LogY ^ 2))) = N3.frac (129808930554674805555009552541607082493202337853188563456419131285795718516415582660226602751096275572949595229638441531360149383544921875) (242331639607903807883540197418370711252716046676536690428989830181025622691670938400555981919560795154773445293773223587580906997484171111064754192384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (242331639607903807883540197418370711252716046676536690428989830181025622691670938400555981919560795154773445293773223587580906997484171111064754192384 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (121165819803951903941770098709185355626358023338268345214494915090512811345835469200277990959780397577386722646886611793790453498742085555532377096192 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (129808930554674805555009552541607082493202337853188563456419131285795718516415582660226602751096275572949595229638441531360149383544921875 : Int) * (121165819803951903941770098709185355626358023338268345214494915090512811345835469200277990959780397577386722646886611793790453498742085555532377096192 : Int) = (129808930554674805555009552541607082493202337853188563456419131285795718516415582660226602751096275572949595229638441531360149383544921875 : Int) * 1 * 242331639607903807883540197418370711252716046676536690428989830181025622691670938400555981919560795154773445293773223587580906997484171111064754192384 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogP6) / ((1 : Rat) - (q11EdgeS005G014082P06LogY ^ 2)))) = N3.frac (129808930554674805555009552541607082493202337853188563456419131285795718516415582660226602751096275572949595229638441531360149383544921875) (121165819803951903941770098709185355626358023338268345214494915090512811345835469200277990959780397577386722646886611793790453498742085555532377096192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G014082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G014082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G014082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G014082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1381523415577 : Int) * 137438953472 - (172690426947 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge70 : (q11EdgeS005G014082P06LogUp - q11EdgeS005G014082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1381523415576 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (172690426947 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 137438953472 * (1381523415576 : Int) = (1 : Int) * 1099511627776 * (172690426947 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G014082P06LogUp - q11EdgeS005G014082P06LogDown) / q11EdgeS005G014082P06LogDown) = N3.frac (1) (1381523415576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (121165819803951903941770098709185355626358023338268345214494915090512811345835469200277990959780397577386722646886611793790453498742085555532377096192 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((403878341327953415658519556112832742955257280691021315749141981580406300797792127066155041709713617990314223237409282615359522600 : Int) * 121165819803951903941770098709185355626358023338268345214494915090512811345835469200277990959780397577386722646886611793790453498742085555532377096192 - (129808930554674805555009552541607082493202337853188563456419131285795718516415582660226602751096275572949595229638441531360149383544921875 : Int) * 1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967) * (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) = (6390537795536688992973310358455763963267586329742366157824622015481440911065763299569478216026432197224003372480160984338585990270510196294357305472475 : Int) * 1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967 * 121165819803951903941770098709185355626358023338268345214494915090512811345835469200277990959780397577386722646886611793790453498742085555532377096192 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogP6) / ((1 : Rat) - (q11EdgeS005G014082P06LogY ^ 2))))) = N3.frac (6390537795536688992973310358455763963267586329742366157824622015481440911065763299569478216026432197224003372480160984338585990270510196294357305472475) (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G014082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((6390537795536688992973310358455763963267586329742366157824622015481440911065763299569478216026432197224003372480160984338585990270510196294357305472475 : Int) * 1 + (0 : Int) * 27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352) * (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) = (6390537795536688992973310358455763963267586329742366157824622015481440911065763299569478216026432197224003372480160984338585990270510196294357305472475 : Int) * 27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogP6) / ((1 : Rat) - (q11EdgeS005G014082P06LogY ^ 2))))) + ((q11EdgeS005G014082P06LogK : Rat) * L2.lo)) = N3.frac (6390537795536688992973310358455763963267586329742366157824622015481440911065763299569478216026432197224003372480160984338585990270510196294357305472475) (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (121165819803951903941770098709185355626358023338268345214494915090512811345835469200277990959780397577386722646886611793790453498742085555532377096192 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((403878341327953415658519556112832742955257280691021315749141981580406300797792127066155041709713617990314223237409282615359522600 : Int) * 121165819803951903941770098709185355626358023338268345214494915090512811345835469200277990959780397577386722646886611793790453498742085555532377096192 + (129808930554674805555009552541607082493202337853188563456419131285795718516415582660226602751096275572949595229638441531360149383544921875 : Int) * 1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967) * (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) = (6390537795596660718889570118622178376541808801854225637912795131798306549719800921524062215215456887695009851794863697334678950257998585309555059378725 : Int) * 1768908061794801815818037074773871561874728905234791526825233800772311847603301972677968862072179852850285783113205490539712614967 * 121165819803951903941770098709185355626358023338268345214494915090512811345835469200277990959780397577386722646886611793790453498742085555532377096192 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogP6) / ((1 : Rat) - (q11EdgeS005G014082P06LogY ^ 2))))) = N3.frac (6390537795596660718889570118622178376541808801854225637912795131798306549719800921524062215215456887695009851794863697334678950257998585309555059378725) (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1381523415576 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((6390537795596660718889570118622178376541808801854225637912795131798306549719800921524062215215456887695009851794863697334678950257998585309555059378725 : Int) * 1381523415576 + (1 : Int) * 27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352) * (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) = (6390537795616920458289675240920151402469993561730376040837726632622552645404789878664780929760161319167826777819989216861945527984920460164280139696677 : Int) * 27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 * 1381523415576 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogP6) / ((1 : Rat) - (q11EdgeS005G014082P06LogY ^ 2))))) + ((q11EdgeS005G014082P06LogUp - q11EdgeS005G014082P06LogDown) / q11EdgeS005G014082P06LogDown)) = N3.frac (6390537795616920458289675240920151402469993561730376040837726632622552645404789878664780929760161319167826777819989216861945527984920460164280139696677) (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G014082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((6390537795616920458289675240920151402469993561730376040837726632622552645404789878664780929760161319167826777819989216861945527984920460164280139696677 : Int) * 1 + (0 : Int) * 27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352) * (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Int) = (6390537795616920458289675240920151402469993561730376040837726632622552645404789878664780929760161319167826777819989216861945527984920460164280139696677 : Int) * 27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogP6) / ((1 : Rat) - (q11EdgeS005G014082P06LogY ^ 2))))) + ((q11EdgeS005G014082P06LogUp - q11EdgeS005G014082P06LogDown) / q11EdgeS005G014082P06LogDown)) + ((q11EdgeS005G014082P06LogK : Rat) * L2.hi)) = N3.frac (6390537795616920458289675240920151402469993561730376040837726632622552645404789878664780929760161319167826777819989216861945527984920460164280139696677) (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Nat) := by decide +kernel
  have hInt113 : (251041273475 : Int) * 27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 ≤ (6390537795536688992973310358455763963267586329742366157824622015481440911065763299569478216026432197224003372480160984338585990270510196294357305472475 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (6390537795536688992973310358455763963267586329742366157824622015481440911065763299569478216026432197224003372480160984338585990270510196294357305472475 : Int) * 1099511627776 < ((251041273475 : Int)+1) * 27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogP6) / ((1 : Rat) - (q11EdgeS005G014082P06LogY ^ 2))))) + ((q11EdgeS005G014082P06LogK : Rat) * L2.lo))) = N3.frac (251041273475) 1099511627776 := root129_rdn_cert (251041273475 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 : Nat) := by decide +kernel
  have hInt117 : ((251041273480 : Int)-1) * 27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 < (6390537795616920458289675240920151402469993561730376040837726632622552645404789878664780929760161319167826777819989216861945527984920460164280139696677 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (6390537795616920458289675240920151402469993561730376040837726632622552645404789878664780929760161319167826777819989216861945527984920460164280139696677 : Int) * 1099511627776 ≤ (251041273480 : Int) * 27989304374712889810548892801821817149688703391139987744548325385908459420887993385264215911709271840376332931430807324365594758209421763327979109220352 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogP6) / ((1 : Rat) - (q11EdgeS005G014082P06LogY ^ 2))))) + ((q11EdgeS005G014082P06LogUp - q11EdgeS005G014082P06LogDown) / q11EdgeS005G014082P06LogDown)) + ((q11EdgeS005G014082P06LogK : Rat) * L2.hi))) = N3.frac (251041273480) 1099511627776 := root129_rup_cert (251041273480 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G014082P06LogPositive.lo = N3.frac (251041273475) (1099511627776) := by simp only [q11EdgeS005G014082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G014082P06LogPositive.hi = N3.frac (31380159185) (137438953472) := by simp only [q11EdgeS005G014082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (251041273475 : Int) * 1099511627776 = (251041273475 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogP6) / ((1 : Rat) - (q11EdgeS005G014082P06LogY ^ 2))))) + ((q11EdgeS005G014082P06LogK : Rat) * L2.lo))) = q11EdgeS005G014082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (251041273480 : Int) * 137438953472 = (31380159185 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P06LogY * q11EdgeS005G014082P06LogP6) / ((1 : Rat) - (q11EdgeS005G014082P06LogY ^ 2))))) + ((q11EdgeS005G014082P06LogUp - q11EdgeS005G014082P06LogDown) / q11EdgeS005G014082P06LogDown)) + ((q11EdgeS005G014082P06LogK : Rat) * L2.hi))) = q11EdgeS005G014082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G014082P06LogValue : QI := ⟨((251041273475 : Rat) / 1099511627776), ((31380159185 : Rat) / 137438953472)⟩
theorem q11EdgeS005G014082P06LogValue_exact : logI q11EdgeS005G014082P06LogArgument = q11EdgeS005G014082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082P06LogArgument q11EdgeS005G014082P06LogK q11EdgeS005G014082P06LogPositive q11EdgeS005G014082P06LogValue q11EdgeS005G014082P06LogK_exact q11EdgeS005G014082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P06LogArgument = N3.frac (65124944911789351029064604244037947954001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830923299199166392004419872000025000000 < (65124944911789351029064604244037947954001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P06LogPositive.lo = N3.frac (251041273475) (1099511627776) := by simp only [q11EdgeS005G014082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082P06LogPositive.hi = N3.frac (31380159185) (137438953472) := by simp only [q11EdgeS005G014082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082P06LogValue.lo = N3.frac (251041273475) (1099511627776) := by simp only [q11EdgeS005G014082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082P06LogValue.hi = N3.frac (31380159185) (137438953472) := by simp only [q11EdgeS005G014082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (251041273475 : Int) * 1099511627776 = (251041273475 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082P06LogPositive.lo = q11EdgeS005G014082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (31380159185 : Int) * 137438953472 = (31380159185 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082P06LogPositive.hi = q11EdgeS005G014082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082P06AtanMagnitude : Rat := ((62124824496877445751 : Rat) / 247518587368750000000)
def q11EdgeS005G014082P06AtanReduced : Rat := ((62124824496877445751 : Rat) / 247518587368750000000)
def q11EdgeS005G014082P06AtanRatio : Rat := ((980710618759783004 : Rat) / 1052199173971877445751)
def q11EdgeS005G014082P06AtanDown : Rat := ((128101071 : Rat) / 137438953472)
def q11EdgeS005G014082P06AtanUp : Rat := ((1024808569 : Rat) / 1099511627776)
def q11EdgeS005G014082P06AtanIndex : Nat := 1
theorem q11EdgeS005G014082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082P06AtanArgument = q11EdgeS005G014082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082P06AtanArgument = N3.frac (-62124824496877445751) (247518587368750000000) := by simp only [q11EdgeS005G014082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-62124824496877445751 : Int) * 1 < (0 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G014082P06AtanArgument) = N3.frac (62124824496877445751) (247518587368750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-62124824496877445751) (247518587368750000000))
  have hBridge8 : q11EdgeS005G014082P06AtanMagnitude = N3.frac (62124824496877445751) (247518587368750000000) := by simp only [q11EdgeS005G014082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (62124824496877445751 : Int) * 247518587368750000000 = (62124824496877445751 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G014082P06AtanArgument) = q11EdgeS005G014082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G014082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082P06AtanMagnitude = q11EdgeS005G014082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G014082P06AtanMagnitude = N3.frac (62124824496877445751) (247518587368750000000) := by simp only [q11EdgeS005G014082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (62124824496877445751 : Int) * 1 ≤ (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P06AtanReduced = N3.frac (62124824496877445751) (247518587368750000000) := by simp only [q11EdgeS005G014082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (62124824496877445751 : Int) * 247518587368750000000 = (62124824496877445751 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P06AtanMagnitude = q11EdgeS005G014082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P06AtanIndex_exact : atIdx q11EdgeS005G014082P06AtanReduced = q11EdgeS005G014082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G014082P06AtanReduced = N3.frac (62124824496877445751) (247518587368750000000) := by simp only [q11EdgeS005G014082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 247518587368750000000 ≤ (62124824496877445751 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (62124824496877445751 : Int) * 8 < (3 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G014082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G014082P06AtanIndex]
theorem q11EdgeS005G014082P06AtanRatio_exact : (q11EdgeS005G014082P06AtanReduced - (q11EdgeS005G014082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082P06AtanReduced * ((q11EdgeS005G014082P06AtanIndex : Rat) / 4)) = q11EdgeS005G014082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G014082P06AtanReduced = N3.frac (62124824496877445751) (247518587368750000000) := by simp only [q11EdgeS005G014082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G014082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G014082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G014082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((62124824496877445751 : Int) * 4 - (1 : Int) * 247518587368750000000) * (247518587368750000000 : Int) = (245177654689945751 : Int) * 247518587368750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082P06AtanReduced - ((q11EdgeS005G014082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (245177654689945751) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (990074349475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62124824496877445751 : Int) * (1 : Int) * (990074349475000000000 : Int) = (62124824496877445751 : Int) * 247518587368750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P06AtanReduced * ((q11EdgeS005G014082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (62124824496877445751) (990074349475000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (990074349475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (990074349475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 990074349475000000000 + (62124824496877445751 : Int) * 1) * (990074349475000000000 : Int) = (1052199173971877445751 : Int) * 1 * 990074349475000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082P06AtanReduced * ((q11EdgeS005G014082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1052199173971877445751) (990074349475000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (990074349475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1052199173971877445751 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1052199173971877445751 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (245177654689945751 : Int) * 990074349475000000000 * (1052199173971877445751 : Int) = (980710618759783004 : Int) * 247518587368750000000 * (1052199173971877445751 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082P06AtanReduced - ((q11EdgeS005G014082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P06AtanReduced * ((q11EdgeS005G014082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (980710618759783004) (1052199173971877445751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082P06AtanRatio = N3.frac (980710618759783004) (1052199173971877445751) := by simp only [q11EdgeS005G014082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1052199173971877445751 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1052199173971877445751 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (980710618759783004 : Int) * 1052199173971877445751 = (980710618759783004 : Int) * 1052199173971877445751 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082P06AtanReduced - ((q11EdgeS005G014082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P06AtanReduced * ((q11EdgeS005G014082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082P06AtanDown_exact : rdn q11EdgeS005G014082P06AtanRatio = q11EdgeS005G014082P06AtanDown := by
  have hBridge1 : q11EdgeS005G014082P06AtanRatio = N3.frac (980710618759783004) (1052199173971877445751) := by simp only [q11EdgeS005G014082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1052199173971877445751 : Nat) := by decide +kernel
  have hInt3 : (1024808568 : Int) * 1052199173971877445751 ≤ (980710618759783004 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (980710618759783004 : Int) * 1099511627776 < ((1024808568 : Int)+1) * 1052199173971877445751 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082P06AtanRatio) = N3.frac (1024808568) 1099511627776 := root129_rdn_cert (1024808568 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1024808568 : Int) * 137438953472 = (128101071 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082P06AtanRatio) = q11EdgeS005G014082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082P06AtanUp_exact : rup q11EdgeS005G014082P06AtanRatio = q11EdgeS005G014082P06AtanUp := by
  have hBridge1 : q11EdgeS005G014082P06AtanRatio = N3.frac (980710618759783004) (1052199173971877445751) := by simp only [q11EdgeS005G014082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1052199173971877445751 : Nat) := by decide +kernel
  have hInt3 : ((1024808569 : Int)-1) * 1052199173971877445751 < (980710618759783004 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (980710618759783004 : Int) * 1099511627776 ≤ (1024808569 : Int) * 1052199173971877445751 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082P06AtanRatio) = N3.frac (1024808569) 1099511627776 := root129_rup_cert (1024808569 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P06AtanUp = N3.frac (1024808569) (1099511627776) := by simp only [q11EdgeS005G014082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1024808569 : Int) * 1099511627776 = (1024808569 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082P06AtanRatio) = q11EdgeS005G014082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082P06AtanH0 : Rat := ((132269879959470002154165129248037239623592049462917075972809692678150914761963575484304291764085246609937012495259 : Rat) / (55 * 2 ^ 370))
def q11EdgeS005G014082P06AtanH1 : Rat := ((7002307518772794713850765313108605661355282053803585286043443842037952765841031484306731663 : Rat) / (165 * 2 ^ 296))
def q11EdgeS005G014082P06AtanH2 : Rat := ((74139807329219275426537034971309864261126957640579293451708203794779 : Rat) / (55 * 2 ^ 222))
def q11EdgeS005G014082P06AtanH3 : Rat := ((3924928502943906269871723899601077471813159751 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G014082P06AtanH4 : Rat := ((207783977557304867279255 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G014082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P06AtanP1 : Rat := ((16409884391347041 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G014082P06AtanP2 : Rat := ((269284305737375246258994499455681 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G014082P06AtanP3 : Rat := ((4418924325554478493642659422809605348260869989921 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G014082P06AtanP4 : Rat := ((72514037316460186969836621365004654338047437693350745805283173761 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G014082P06AtanP5 : Rat := ((1189946969112936893553605220503966061779407665467791768902863214610585942456191201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G014082P06AtanP6 : Rat := ((19526892194977102631801257562199882540116560420831653277388982183918155953337548546657382641586241 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G014082P06AtanH6_exact : hsum (-q11EdgeS005G014082P06AtanDown ^ 2) 6 0 = q11EdgeS005G014082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge8 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (-16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082P06AtanH5_exact : hsum (-q11EdgeS005G014082P06AtanDown ^ 2) 5 1 = q11EdgeS005G014082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge8 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (-16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-16409884391347041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH6)) = q11EdgeS005G014082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P06AtanDown ^ 2) 5 0 q11EdgeS005G014082P06AtanH6 q11EdgeS005G014082P06AtanH5 q11EdgeS005G014082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7bd468504ff282b6 : q11EdgeS005G014082P06AtanH4 = N3.frac (207783977557304867279255) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanH4_exact : hsum (-q11EdgeS005G014082P06AtanDown ^ 2) 4 2 = q11EdgeS005G014082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge8 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (-16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P06AtanH4 = N3.frac (207783977557304867279255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7bd468504ff282b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16409884391347041 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-16409884391347041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH5) = N3.frac (-16409884391347041) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-16409884391347041 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207783977557304867279255 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH5)) = N3.frac (207783977557304867279255) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207783977557304867279255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207783977557304867279255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH5)) = q11EdgeS005G014082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P06AtanDown ^ 2) 4 1 q11EdgeS005G014082P06AtanH5 q11EdgeS005G014082P06AtanH4 q11EdgeS005G014082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_62f7c17f310be9fa : q11EdgeS005G014082P06AtanH3 = N3.frac (3924928502943906269871723899601077471813159751) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanH3_exact : hsum (-q11EdgeS005G014082P06AtanDown ^ 2) 3 3 = q11EdgeS005G014082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge8 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (-16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P06AtanH3 = N3.frac (3924928502943906269871723899601077471813159751) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_62f7c17f310be9fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P06AtanH4 = N3.frac (207783977557304867279255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7bd468504ff282b6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16409884391347041 : Int) * (207783977557304867279255 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-378856783343291223216626433450462770495 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH4) = N3.frac (-378856783343291223216626433450462770495) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-378856783343291223216626433450462770495 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3924928502943906269871723899601077471813159751 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH4)) = N3.frac (3924928502943906269871723899601077471813159751) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3924928502943906269871723899601077471813159751 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3924928502943906269871723899601077471813159751 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH4)) = q11EdgeS005G014082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P06AtanDown ^ 2) 3 2 q11EdgeS005G014082P06AtanH4 q11EdgeS005G014082P06AtanH3 q11EdgeS005G014082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0e5f18df3291bd14 : q11EdgeS005G014082P06AtanH2 = N3.frac (74139807329219275426537034971309864261126957640579293451708203794779) (((55 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanH2_exact : hsum (-q11EdgeS005G014082P06AtanDown ^ 2) 2 4 = q11EdgeS005G014082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge8 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (-16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P06AtanH2 = N3.frac (74139807329219275426537034971309864261126957640579293451708203794779) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0e5f18df3291bd14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P06AtanH3 = N3.frac (3924928502943906269871723899601077471813159751) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_62f7c17f310be9fa
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16409884391347041 : Int) * (3924928502943906269871723899601077471813159751 : Int) * (((11 * 2 ^ 222 : Nat) : Int) : Int) = (-9201088996801759451303598824018275037904281456174265344878113 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH3) = N3.frac (-9201088996801759451303598824018275037904281456174265344878113) (((11 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 222 : Nat) : Int) + (-9201088996801759451303598824018275037904281456174265344878113 : Int) * 5) * (((55 * 2 ^ 222 : Nat) : Int) : Int) = (74139807329219275426537034971309864261126957640579293451708203794779 : Int) * 5 * ((11 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH3)) = N3.frac (74139807329219275426537034971309864261126957640579293451708203794779) (((55 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (74139807329219275426537034971309864261126957640579293451708203794779 : Int) * ((55 * 2 ^ 222 : Nat) : Int) = (74139807329219275426537034971309864261126957640579293451708203794779 : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH3)) = q11EdgeS005G014082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P06AtanDown ^ 2) 2 3 q11EdgeS005G014082P06AtanH3 q11EdgeS005G014082P06AtanH2 q11EdgeS005G014082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_70059927a1378587 : q11EdgeS005G014082P06AtanH1 = N3.frac (7002307518772794713850765313108605661355282053803585286043443842037952765841031484306731663) (((165 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanH1_exact : hsum (-q11EdgeS005G014082P06AtanDown ^ 2) 1 5 = q11EdgeS005G014082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge8 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (-16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P06AtanH1 = N3.frac (7002307518772794713850765313108605661355282053803585286043443842037952765841031484306731663) (((165 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_70059927a1378587
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P06AtanH2 = N3.frac (74139807329219275426537034971309864261126957640579293451708203794779) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0e5f18df3291bd14
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-16409884391347041 : Int) * (74139807329219275426537034971309864261126957640579293451708203794779 : Int) * (((55 * 2 ^ 296 : Nat) : Int) : Int) = (-1216625667069232338913599543922419713516474356858506096317539244317365146147732898939 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH2) = N3.frac (-1216625667069232338913599543922419713516474356858506096317539244317365146147732898939) (((55 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 296 : Nat) : Int) + (-1216625667069232338913599543922419713516474356858506096317539244317365146147732898939 : Int) * 3) * (((165 * 2 ^ 296 : Nat) : Int) : Int) = (7002307518772794713850765313108605661355282053803585286043443842037952765841031484306731663 : Int) * 3 * ((55 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH2)) = N3.frac (7002307518772794713850765313108605661355282053803585286043443842037952765841031484306731663) (((165 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (7002307518772794713850765313108605661355282053803585286043443842037952765841031484306731663 : Int) * ((165 * 2 ^ 296 : Nat) : Int) = (7002307518772794713850765313108605661355282053803585286043443842037952765841031484306731663 : Int) * ((165 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH2)) = q11EdgeS005G014082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P06AtanDown ^ 2) 1 4 q11EdgeS005G014082P06AtanH2 q11EdgeS005G014082P06AtanH1 q11EdgeS005G014082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ce8c6ca3b64bc0d1 : q11EdgeS005G014082P06AtanH0 = N3.frac (132269879959470002154165129248037239623592049462917075972809692678150914761963575484304291764085246609937012495259) (((55 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanH0_exact : hsum (-q11EdgeS005G014082P06AtanDown ^ 2) 0 6 = q11EdgeS005G014082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge8 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (-16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P06AtanH0 = N3.frac (132269879959470002154165129248037239623592049462917075972809692678150914761963575484304291764085246609937012495259) (((55 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ce8c6ca3b64bc0d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P06AtanH1 = N3.frac (7002307518772794713850765313108605661355282053803585286043443842037952765841031484306731663) (((165 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_70059927a1378587
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-16409884391347041 : Int) * (7002307518772794713850765313108605661355282053803585286043443842037952765841031484306731663 : Int) * (((55 * 2 ^ 370 : Nat) : Int) : Int) = (-38302352285240570417963138221758206391691599499145424934838543097532491172051571235824944926744821565353061 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((165 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH1) = N3.frac (-38302352285240570417963138221758206391691599499145424934838543097532491172051571235824944926744821565353061) (((55 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 370 : Nat) : Int) + (-38302352285240570417963138221758206391691599499145424934838543097532491172051571235824944926744821565353061 : Int) * 1) * (((55 * 2 ^ 370 : Nat) : Int) : Int) = (132269879959470002154165129248037239623592049462917075972809692678150914761963575484304291764085246609937012495259 : Int) * 1 * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH1)) = N3.frac (132269879959470002154165129248037239623592049462917075972809692678150914761963575484304291764085246609937012495259) (((55 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (132269879959470002154165129248037239623592049462917075972809692678150914761963575484304291764085246609937012495259 : Int) * ((55 * 2 ^ 370 : Nat) : Int) = (132269879959470002154165129248037239623592049462917075972809692678150914761963575484304291764085246609937012495259 : Int) * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P06AtanDown ^ 2)) * q11EdgeS005G014082P06AtanH1)) = q11EdgeS005G014082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P06AtanDown ^ 2) 0 5 q11EdgeS005G014082P06AtanH1 q11EdgeS005G014082P06AtanH0 q11EdgeS005G014082P06AtanH1_exact hBridge33
theorem q11EdgeS005G014082P06AtanP0_exact : (q11EdgeS005G014082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G014082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6dbd6d8f0d0b3c0e : q11EdgeS005G014082P06AtanP1 = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanP1_exact : (q11EdgeS005G014082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G014082P06AtanP1 = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6dbd6d8f0d0b3c0e
  have hBridge2 : q11EdgeS005G014082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge10 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16409884391347041 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P06AtanP0 * (q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16409884391347041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (16409884391347041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P06AtanP0 * (q11EdgeS005G014082P06AtanDown ^ 2)) = q11EdgeS005G014082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P06AtanDown ^ 2) 0 q11EdgeS005G014082P06AtanP0 q11EdgeS005G014082P06AtanP1 q11EdgeS005G014082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f47779d62edfbdc2 : q11EdgeS005G014082P06AtanP2 = N3.frac (269284305737375246258994499455681) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanP2_exact : (q11EdgeS005G014082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G014082P06AtanP2 = N3.frac (269284305737375246258994499455681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f47779d62edfbdc2
  have hBridge2 : q11EdgeS005G014082P06AtanP1 = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6dbd6d8f0d0b3c0e
  have hBridge3 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge10 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16409884391347041 : Int) * (16409884391347041 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (269284305737375246258994499455681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P06AtanP1 * (q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (269284305737375246258994499455681) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269284305737375246258994499455681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (269284305737375246258994499455681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P06AtanP1 * (q11EdgeS005G014082P06AtanDown ^ 2)) = q11EdgeS005G014082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P06AtanDown ^ 2) 1 q11EdgeS005G014082P06AtanP1 q11EdgeS005G014082P06AtanP2 q11EdgeS005G014082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_72a6154808980179 : q11EdgeS005G014082P06AtanP3 = N3.frac (4418924325554478493642659422809605348260869989921) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanP3_exact : (q11EdgeS005G014082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G014082P06AtanP3 = N3.frac (4418924325554478493642659422809605348260869989921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_72a6154808980179
  have hBridge2 : q11EdgeS005G014082P06AtanP2 = N3.frac (269284305737375246258994499455681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f47779d62edfbdc2
  have hBridge3 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge10 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (269284305737375246258994499455681 : Int) * (16409884391347041 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (4418924325554478493642659422809605348260869989921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P06AtanP2 * (q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (4418924325554478493642659422809605348260869989921) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4418924325554478493642659422809605348260869989921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (4418924325554478493642659422809605348260869989921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P06AtanP2 * (q11EdgeS005G014082P06AtanDown ^ 2)) = q11EdgeS005G014082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P06AtanDown ^ 2) 2 q11EdgeS005G014082P06AtanP2 q11EdgeS005G014082P06AtanP3 q11EdgeS005G014082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_94fb55fa7079049c : q11EdgeS005G014082P06AtanP4 = N3.frac (72514037316460186969836621365004654338047437693350745805283173761) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanP4_exact : (q11EdgeS005G014082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G014082P06AtanP4 = N3.frac (72514037316460186969836621365004654338047437693350745805283173761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_94fb55fa7079049c
  have hBridge2 : q11EdgeS005G014082P06AtanP3 = N3.frac (4418924325554478493642659422809605348260869989921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_72a6154808980179
  have hBridge3 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge10 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4418924325554478493642659422809605348260869989921 : Int) * (16409884391347041 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (72514037316460186969836621365004654338047437693350745805283173761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P06AtanP3 * (q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (72514037316460186969836621365004654338047437693350745805283173761) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72514037316460186969836621365004654338047437693350745805283173761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (72514037316460186969836621365004654338047437693350745805283173761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P06AtanP3 * (q11EdgeS005G014082P06AtanDown ^ 2)) = q11EdgeS005G014082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P06AtanDown ^ 2) 3 q11EdgeS005G014082P06AtanP3 q11EdgeS005G014082P06AtanP4 q11EdgeS005G014082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a0abec16c288b7d0 : q11EdgeS005G014082P06AtanP5 = N3.frac (1189946969112936893553605220503966061779407665467791768902863214610585942456191201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanP5_exact : (q11EdgeS005G014082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G014082P06AtanP5 = N3.frac (1189946969112936893553605220503966061779407665467791768902863214610585942456191201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a0abec16c288b7d0
  have hBridge2 : q11EdgeS005G014082P06AtanP4 = N3.frac (72514037316460186969836621365004654338047437693350745805283173761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_94fb55fa7079049c
  have hBridge3 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge10 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72514037316460186969836621365004654338047437693350745805283173761 : Int) * (16409884391347041 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1189946969112936893553605220503966061779407665467791768902863214610585942456191201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P06AtanP4 * (q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (1189946969112936893553605220503966061779407665467791768902863214610585942456191201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1189946969112936893553605220503966061779407665467791768902863214610585942456191201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1189946969112936893553605220503966061779407665467791768902863214610585942456191201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P06AtanP4 * (q11EdgeS005G014082P06AtanDown ^ 2)) = q11EdgeS005G014082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P06AtanDown ^ 2) 4 q11EdgeS005G014082P06AtanP4 q11EdgeS005G014082P06AtanP5 q11EdgeS005G014082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0dc5e5b2698a3369 : q11EdgeS005G014082P06AtanP6 = N3.frac (19526892194977102631801257562199882540116560420831653277388982183918155953337548546657382641586241) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanP6_exact : (q11EdgeS005G014082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G014082P06AtanP6 = N3.frac (19526892194977102631801257562199882540116560420831653277388982183918155953337548546657382641586241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0dc5e5b2698a3369
  have hBridge2 : q11EdgeS005G014082P06AtanP5 = N3.frac (1189946969112936893553605220503966061779407665467791768902863214610585942456191201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a0abec16c288b7d0
  have hBridge3 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128101071 : Int) * (128101071 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16409884391347041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P06AtanDown ^ 2) = (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanDown) := pow_two q11EdgeS005G014082P06AtanDown
  have hBridge10 : (q11EdgeS005G014082P06AtanDown ^ 2) = N3.frac (16409884391347041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1189946969112936893553605220503966061779407665467791768902863214610585942456191201 : Int) * (16409884391347041 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (19526892194977102631801257562199882540116560420831653277388982183918155953337548546657382641586241 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P06AtanP5 * (q11EdgeS005G014082P06AtanDown ^ 2)) = N3.frac (19526892194977102631801257562199882540116560420831653277388982183918155953337548546657382641586241) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19526892194977102631801257562199882540116560420831653277388982183918155953337548546657382641586241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (19526892194977102631801257562199882540116560420831653277388982183918155953337548546657382641586241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P06AtanP5 * (q11EdgeS005G014082P06AtanDown ^ 2)) = q11EdgeS005G014082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P06AtanDown ^ 2) 5 q11EdgeS005G014082P06AtanP5 q11EdgeS005G014082P06AtanP6 q11EdgeS005G014082P06AtanP5_exact hBridge19
def q11EdgeS005G014082P06AtanSeries : QI := ⟨((4160799145375643211132997830689653171634911338757539788467169825864224508092854993736771205151165920791376178541802698989710792797260145425440583 : Rat) / (715 * 2 ^ 481)), ((4160799149435718897627989445867516630034467405756175170118658126032973115219401771204626921989822000287371668477806856292256731606704311416332473 : Rat) / (715 * 2 ^ 481))⟩
def q11EdgeS005G014082P06AtanShifted : QI := ⟨((104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071 : Rat) / (68187713623046875 * 2 ^ 481)), ((104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457 : Rat) / (68187713623046875 * 2 ^ 481))⟩
def q11EdgeS005G014082P06AtanPositive : QI := ⟨((104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071 : Rat) / (68187713623046875 * 2 ^ 481)), ((104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457 : Rat) / (68187713623046875 * 2 ^ 481))⟩
def q11EdgeS005G014082P06AtanValue : QI := ⟨((-135190848469 : Rat) / 549755813888), ((-33797712117 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_679960dcf7b11e90 : q11EdgeS005G014082P06AtanSeries.lo = N3.frac (4160799145375643211132997830689653171634911338757539788467169825864224508092854993736771205151165920791376178541802698989710792797260145425440583) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_943d7ff40bb2c7c3 : q11EdgeS005G014082P06AtanSeries.hi = N3.frac (4160799149435718897627989445867516630034467405756175170118658126032973115219401771204626921989822000287371668477806856292256731606704311416332473) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanSeries_exact : atser q11EdgeS005G014082P06AtanRatio = q11EdgeS005G014082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082P06AtanRatio q11EdgeS005G014082P06AtanDown q11EdgeS005G014082P06AtanUp q11EdgeS005G014082P06AtanH0 q11EdgeS005G014082P06AtanP6 q11EdgeS005G014082P06AtanSeries
    q11EdgeS005G014082P06AtanDown_exact q11EdgeS005G014082P06AtanUp_exact q11EdgeS005G014082P06AtanH0_exact q11EdgeS005G014082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P06AtanDown = N3.frac (128101071) (137438953472) := by simp only [q11EdgeS005G014082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P06AtanUp = N3.frac (1024808569) (1099511627776) := by simp only [q11EdgeS005G014082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P06AtanH0 = N3.frac (132269879959470002154165129248037239623592049462917075972809692678150914761963575484304291764085246609937012495259) (((55 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ce8c6ca3b64bc0d1
  have hBridge7 : q11EdgeS005G014082P06AtanP6 = N3.frac (19526892194977102631801257562199882540116560420831653277388982183918155953337548546657382641586241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0dc5e5b2698a3369
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (128101071 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G014082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (128101071 : Int) * (132269879959470002154165129248037239623592049462917075972809692678150914761963575484304291764085246609937012495259 : Int) * (((55 * 2 ^ 407 : Nat) : Int) : Int) = (16943913283849543868320860167526995043665778403284652216305288511251990480637244082528723464875799426032050543183060322389 : Int) * 137438953472 * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanH0) = N3.frac (16943913283849543868320860167526995043665778403284652216305288511251990480637244082528723464875799426032050543183060322389) (((55 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (128101071 : Int) * (19526892194977102631801257562199882540116560420831653277388982183918155953337548546657382641586241 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2501415803478107667610659752864654069463131854744745495534188701359834753967565993341304186444006610964111 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanP6) = N3.frac (2501415803478107667610659752864654069463131854744745495534188701359834753967565993341304186444006610964111) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2501415803478107667610659752864654069463131854744745495534188701359834753967565993341304186444006610964111 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2501415803478107667610659752864654069463131854744745495534188701359834753967565993341304186444006610964111 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanP6) / (13 : Rat)) = N3.frac (2501415803478107667610659752864654069463131854744745495534188701359834753967565993341304186444006610964111) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((16943913283849543868320860167526995043665778403284652216305288511251990480637244082528723464875799426032050543183060322389 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2501415803478107667610659752864654069463131854744745495534188701359834753967565993341304186444006610964111 : Int) * ((55 * 2 ^ 407 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (4160799145375643211132997830689653171634911338757539788467169825864224508092854993736771205151165920791376178541802698989710792797260145425440583 : Int) * ((55 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanH0) - ((q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanP6) / (13 : Rat))) = N3.frac (4160799145375643211132997830689653171634911338757539788467169825864224508092854993736771205151165920791376178541802698989710792797260145425440583) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((16943913283849543868320860167526995043665778403284652216305288511251990480637244082528723464875799426032050543183060322389 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2501415803478107667610659752864654069463131854744745495534188701359834753967565993341304186444006610964111 : Int) * ((55 * 2 ^ 407 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (4160799145375643211132997830689653171910067077140131631904342398679336455733799497758693209659926677940958001478234958257254253306100872631492793 : Int) * ((55 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanH0) + ((q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanP6) / (13 : Rat))) = N3.frac (4160799145375643211132997830689653171910067077140131631904342398679336455733799497758693209659926677940958001478234958257254253306100872631492793) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1024808569 : Int) * 137438953472 - (128101071 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G014082P06AtanUp - q11EdgeS005G014082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((4160799145375643211132997830689653171910067077140131631904342398679336455733799497758693209659926677940958001478234958257254253306100872631492793 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 481 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (4160799149435718897627989445867516630034467405756175170118658126032973115219401771204626921989822000287371668477806856292256731606704311416332473 : Int) * ((715 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanH0) + ((q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P06AtanUp - q11EdgeS005G014082P06AtanDown)) = N3.frac (4160799149435718897627989445867516630034467405756175170118658126032973115219401771204626921989822000287371668477806856292256731606704311416332473) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G014082P06AtanSeries.lo = N3.frac (4160799145375643211132997830689653171634911338757539788467169825864224508092854993736771205151165920791376178541802698989710792797260145425440583) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_679960dcf7b11e90
  have hBridge52 : q11EdgeS005G014082P06AtanSeries.hi = N3.frac (4160799149435718897627989445867516630034467405756175170118658126032973115219401771204626921989822000287371668477806856292256731606704311416332473) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_943d7ff40bb2c7c3
  have hInt53 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (4160799145375643211132997830689653171634911338757539788467169825864224508092854993736771205151165920791376178541802698989710792797260145425440583 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (4160799145375643211132997830689653171634911338757539788467169825864224508092854993736771205151165920791376178541802698989710792797260145425440583 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanH0) - ((q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanP6) / (13 : Rat))) = q11EdgeS005G014082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (4160799149435718897627989445867516630034467405756175170118658126032973115219401771204626921989822000287371668477806856292256731606704311416332473 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (4160799149435718897627989445867516630034467405756175170118658126032973115219401771204626921989822000287371668477806856292256731606704311416332473 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanH0) + ((q11EdgeS005G014082P06AtanDown * q11EdgeS005G014082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P06AtanUp - q11EdgeS005G014082P06AtanDown)) = q11EdgeS005G014082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6642cb9b7d3e8e9d : q11EdgeS005G014082P06AtanShifted.lo = N3.frac (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a33903d639bd247 : q11EdgeS005G014082P06AtanShifted.hi = N3.frac (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanShifted_exact : atanS q11EdgeS005G014082P06AtanReduced = q11EdgeS005G014082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082P06AtanReduced q11EdgeS005G014082P06AtanRatio q11EdgeS005G014082P06AtanIndex q11EdgeS005G014082P06AtanSeries q11EdgeS005G014082P06AtanShifted
    q11EdgeS005G014082P06AtanIndex_exact q11EdgeS005G014082P06AtanRatio_exact q11EdgeS005G014082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P06AtanSeries.lo = N3.frac (4160799145375643211132997830689653171634911338757539788467169825864224508092854993736771205151165920791376178541802698989710792797260145425440583) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_679960dcf7b11e90
  have hBridge9 : q11EdgeS005G014082P06AtanSeries.hi = N3.frac (4160799149435718897627989445867516630034467405756175170118658126032973115219401771204626921989822000287371668477806856292256731606704311416332473) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_943d7ff40bb2c7c3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 481 : Nat) : Int) + (4160799145375643211132997830689653171634911338757539788467169825864224508092854993736771205151165920791376178541802698989710792797260145425440583 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) = (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071 : Int) * 1000000000000000000000 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G014082P06AtanSeries.lo) = N3.frac (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 481 : Nat) : Int) + (4160799149435718897627989445867516630034467405756175170118658126032973115219401771204626921989822000287371668477806856292256731606704311416332473 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) = (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457 : Int) * 1000000000000000000000 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G014082P06AtanSeries.hi) = N3.frac (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082P06AtanShifted.lo = N3.frac (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6642cb9b7d3e8e9d
  have hBridge21 : q11EdgeS005G014082P06AtanShifted.hi = N3.frac (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9a33903d639bd247
  have hInt22 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G014082P06AtanSeries.lo) = q11EdgeS005G014082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G014082P06AtanSeries.hi) = q11EdgeS005G014082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6c3a6a5f8a438b80 : q11EdgeS005G014082P06AtanPositive.lo = N3.frac (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aed93e38332c9918 : q11EdgeS005G014082P06AtanPositive.hi = N3.frac (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G014082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P06AtanPositive_exact : atanP q11EdgeS005G014082P06AtanMagnitude = q11EdgeS005G014082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082P06AtanMagnitude q11EdgeS005G014082P06AtanReduced q11EdgeS005G014082P06AtanShifted q11EdgeS005G014082P06AtanPositive
    q11EdgeS005G014082P06AtanReduced_exact q11EdgeS005G014082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P06AtanMagnitude = N3.frac (62124824496877445751) (247518587368750000000) := by simp only [q11EdgeS005G014082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (62124824496877445751 : Int) * 1 ≤ (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P06AtanShifted.lo = N3.frac (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6642cb9b7d3e8e9d
  have hBridge10 : q11EdgeS005G014082P06AtanShifted.hi = N3.frac (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9a33903d639bd247
  have hBridge11 : q11EdgeS005G014082P06AtanPositive.lo = N3.frac (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6c3a6a5f8a438b80
  have hBridge12 : q11EdgeS005G014082P06AtanPositive.hi = N3.frac (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aed93e38332c9918
  have hInt13 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G014082P06AtanShifted.lo = q11EdgeS005G014082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G014082P06AtanShifted.hi = q11EdgeS005G014082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G014082P06AtanValue_exact : atanI q11EdgeS005G014082P06AtanArgument = q11EdgeS005G014082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082P06AtanArgument q11EdgeS005G014082P06AtanMagnitude q11EdgeS005G014082P06AtanPositive q11EdgeS005G014082P06AtanValue
    q11EdgeS005G014082P06AtanMagnitude_exact q11EdgeS005G014082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P06AtanArgument = N3.frac (-62124824496877445751) (247518587368750000000) := by simp only [q11EdgeS005G014082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-62124824496877445751 : Int) * 1 < (0 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P06AtanPositive.lo = N3.frac (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6c3a6a5f8a438b80
  have hBridge10 : q11EdgeS005G014082P06AtanPositive.hi = N3.frac (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aed93e38332c9918
  have hBridge11 : (-q11EdgeS005G014082P06AtanPositive.hi) = N3.frac (-104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457) (((68187713623046875 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((68187713623046875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : (-270381696938 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) ≤ (-104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 321186420614508232612508427724592184056586289536013849098080483947050619680438937816398856816421218609722427831467733514968978006801608191330569046961651730874368 rfl
  have hInt14 : (-104691520100418858523243626049333457487231971602569014605423525101367127360047319142358107600732979664173560707299197342894586500608276035371187467236680668932457 : Int) * 1099511627776 < ((-270381696938 : Int)+1) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104543371689709000175165907622032935841303357376647583714476207438626869267645401017604374936050087119051882423927342353684377135923597038237430953038348269125631 rfl
  have hBridge15 : (rdn (-q11EdgeS005G014082P06AtanPositive.hi)) = N3.frac (-270381696938) 1099511627776 := root129_rdn_cert (-270381696938 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G014082P06AtanPositive.lo) = N3.frac (-104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071) (((68187713623046875 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((68187713623046875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((-270381696936 : Int)-1) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) < (-104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 321186421550697946470805002577216607702306109552371141037614896300227053380862292368113611481924455971670256045993690340102975752519083778749791460213610621435903 rfl
  have hInt19 : (-104691520100031659531904591733358115572086963120188425023352938039657669380980114125077870508727899846111725328204349549809521520881802502935591659165280551442071 : Int) * 1099511627776 ≤ (-270381696936 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104543370753519286316869332769408512195583537360290291774941795085450435567222046465889620270546849757104054209401385528550379390206121450818208539786389378564096 rfl
  have hBridge20 : (rup (-q11EdgeS005G014082P06AtanPositive.lo)) = N3.frac (-270381696936) 1099511627776 := root129_rup_cert (-270381696936 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G014082P06AtanValue.lo = N3.frac (-135190848469) (549755813888) := by simp only [q11EdgeS005G014082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G014082P06AtanValue.hi = N3.frac (-33797712117) (137438953472) := by simp only [q11EdgeS005G014082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-270381696938 : Int) * 549755813888 = (-135190848469 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G014082P06AtanPositive.hi)) = q11EdgeS005G014082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-270381696936 : Int) * 137438953472 = (-33797712117 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G014082P06AtanPositive.lo)) = q11EdgeS005G014082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G014082P06 : EV := ⟨⟨((-28179574561 : Rat) / 1099511627776), ((-28179574557 : Rat) / 1099511627776)⟩, ⟨((251041273475 : Rat) / 2199023255552), ((31380159185 : Rat) / 274877906944)⟩, ⟨((-135190848469 : Rat) / 549755813888), ((-33797712117 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G014082P06AtU_exact : edge q11EdgeS005G014082P06U q11EdgeS005G014082Y = q11EdgeS005G014082P06 := by
  refine q11Edge082_exact q11EdgeS005G014082P06U q11EdgeS005G014082Y q11EdgeS005G014082P06LogArgument q11EdgeS005G014082P06AtanArgument q11EdgeS005G014082P06LogValue q11EdgeS005G014082P06AtanValue q11EdgeS005G014082P06
    q11EdgeS005G014082P06LogArgument_exact q11EdgeS005G014082P06AtanArgument_exact q11EdgeS005G014082P06LogValue_exact q11EdgeS005G014082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P06U = N3.frac (-62124824496877445751) (227664057987200005000) := by simp only [q11EdgeS005G014082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-62124824496877445751 : Int) * 1 < (0 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G014082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082P06LogValue.lo = N3.frac (251041273475) (1099511627776) := by simp only [q11EdgeS005G014082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082P06LogValue.hi = N3.frac (31380159185) (137438953472) := by simp only [q11EdgeS005G014082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (251041273475 : Int) * (2199023255552 : Int) = (251041273475 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.lo) = N3.frac (251041273475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (31380159185 : Int) * (274877906944 : Int) = (31380159185 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.hi) = N3.frac (31380159185) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082P06AtanValue.lo = N3.frac (-135190848469) (549755813888) := by simp only [q11EdgeS005G014082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082P06AtanValue.hi = N3.frac (-33797712117) (137438953472) := by simp only [q11EdgeS005G014082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((31380159185 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-243497747759 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.hi) - (1 : Rat)) = N3.frac (-243497747759) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3681165867405822524559196160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-62124824496877445751 : Int) * (-243497747759 : Int) * (3681165867405822524559196160000 : Int) = (889838520288988727565482607177 : Int) * 227664057987200005000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.hi) - (1 : Rat))) = N3.frac (889838520288988727565482607177) (3681165867405822524559196160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (-135190848469 : Int) * (1564495493647474572937658368 : Int) = (-418278097977870233449296875 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082P06AtanValue.lo) = N3.frac (-418278097977870233449296875) (1564495493647474572937658368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3681165867405822524559196160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (62579819745898982917506334720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((889838520288988727565482607177 : Int) * 1564495493647474572937658368 + (-418278097977870233449296875 : Int) * 3681165867405822524559196160000) * (62579819745898982917506334720000 : Int) = (-1603869074202000969358670677991 : Int) * 3681165867405822524559196160000 * 1564495493647474572937658368 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P06AtanValue.lo)) = N3.frac (-1603869074202000969358670677991) (62579819745898982917506334720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((251041273475 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1947981982077 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1947981982077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-62124824496877445751 : Int) * (-1947981982077 : Int) * (500638557967191863340050677760000 : Int) = (121018038759613091071390021804827 : Int) * 227664057987200005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.lo) - (1 : Rat))) = N3.frac (121018038759613091071390021804827) (500638557967191863340050677760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (391123873411868643234414592 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (-33797712117 : Int) * (391123873411868643234414592 : Int) = (-104569524493694062776796875 : Int) * 45532811597440001 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082P06AtanValue.hi) = N3.frac (-104569524493694062776796875) (391123873411868643234414592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (391123873411868643234414592 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((121018038759613091071390021804827 : Int) * 391123873411868643234414592 + (-104569524493694062776796875 : Int) * 500638557967191863340050677760000) * (500638557967191863340050677760000 : Int) = (-12830952592315309282909978195173 : Int) * 500638557967191863340050677760000 * 391123873411868643234414592 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P06AtanValue.hi)) = N3.frac (-12830952592315309282909978195173) (500638557967191863340050677760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (62579819745898982917506334720000 : Nat) := by decide +kernel
  have hInt79 : (-28179574561 : Int) * 62579819745898982917506334720000 ≤ (-1603869074202000969358670677991 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1603869074202000969358670677991 : Int) * 1099511627776 < ((-28179574561 : Int)+1) * 62579819745898982917506334720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P06AtanValue.lo))) = N3.frac (-28179574561) 1099511627776 := root129_rdn_cert (-28179574561 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (500638557967191863340050677760000 : Nat) := by decide +kernel
  have hInt83 : ((-28179574557 : Int)-1) * 500638557967191863340050677760000 < (-12830952592315309282909978195173 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-12830952592315309282909978195173 : Int) * 1099511627776 ≤ (-28179574557 : Int) * 500638557967191863340050677760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P06AtanValue.hi))) = N3.frac (-28179574557) 1099511627776 := root129_rup_cert (-28179574557 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082P06.g.lo = N3.frac (-28179574561) (1099511627776) := by simp only [q11EdgeS005G014082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-28179574561 : Int) * 1099511627776 = (-28179574561 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P06AtanValue.lo))) = q11EdgeS005G014082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082P06.g.hi = N3.frac (-28179574557) (1099511627776) := by simp only [q11EdgeS005G014082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-28179574557 : Int) * 1099511627776 = (-28179574557 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P06AtanValue.hi))) = q11EdgeS005G014082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082P06.l.lo = N3.frac (251041273475) (2199023255552) := by simp only [q11EdgeS005G014082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (251041273475 : Int) * 2199023255552 = (251041273475 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.lo) = q11EdgeS005G014082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082P06.l.hi = N3.frac (31380159185) (274877906944) := by simp only [q11EdgeS005G014082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (31380159185 : Int) * 274877906944 = (31380159185 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P06LogValue.hi) = q11EdgeS005G014082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082P06.a.lo = N3.frac (-135190848469) (549755813888) := by simp only [q11EdgeS005G014082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-135190848469 : Int) * 549755813888 = (-135190848469 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082P06AtanValue.lo = q11EdgeS005G014082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082P06.a.hi = N3.frac (-33797712117) (137438953472) := by simp only [q11EdgeS005G014082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-33797712117 : Int) * 137438953472 = (-33797712117 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082P06AtanValue.hi = q11EdgeS005G014082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082P06_exact : edge (q11EdgeS005G014082X - pinnedEdge 6) q11EdgeS005G014082Y = q11EdgeS005G014082P06 := by
  rw [q11EdgeS005G014082P06U_exact]
  exact q11EdgeS005G014082P06AtU_exact

end Li2Lean.P0.Q11Data
end
