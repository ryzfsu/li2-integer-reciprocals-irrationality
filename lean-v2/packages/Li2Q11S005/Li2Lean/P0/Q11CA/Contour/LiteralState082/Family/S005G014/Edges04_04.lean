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

def q11EdgeS005G014082P04U : Rat := ((-5208810000077444501 : Rat) / 227664057987200005000)
def q11EdgeS005G014082P04LogArgument : Rat := ((61292582794638433835859076117650735139001 : Rat) / 51830923299199166392004419872000025000000)
def q11EdgeS005G014082P04AtanArgument : Rat := ((-5208810000077444501 : Rat) / 247518587368750000000)
theorem q11EdgeS005G014082P04U_exact : q11EdgeS005G014082X - pinnedEdge 4 = q11EdgeS005G014082P04U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 32 - (24 : Int) * 227664057987200005000) * (227664057987200005000 : Int) = (-5208810000077444501 : Int) * 227664057987200005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X - pinnedEdge 4) = N3.frac (-5208810000077444501) (227664057987200005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082P04U = N3.frac (-5208810000077444501) (227664057987200005000) := by simp only [q11EdgeS005G014082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-5208810000077444501 : Int) * 227664057987200005000 = (-5208810000077444501 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X - pinnedEdge 4) = q11EdgeS005G014082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082P04LogArgument_exact : q11EdgeS005G014082P04U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082P04LogArgument := by
  have hBridge1 : q11EdgeS005G014082P04U = N3.frac (-5208810000077444501) (227664057987200005000) := by simp only [q11EdgeS005G014082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5208810000077444501 : Int) * (-5208810000077444501 : Int) * (51830923299199166392004419872000025000000 : Int) = (27131701616906787382513617650735139001 : Int) * 227664057987200005000 * 227664057987200005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P04U * q11EdgeS005G014082P04U) = N3.frac (27131701616906787382513617650735139001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04U ^ 2) = (q11EdgeS005G014082P04U * q11EdgeS005G014082P04U) := pow_two q11EdgeS005G014082P04U
  have hBridge8 : (q11EdgeS005G014082P04U ^ 2) = N3.frac (27131701616906787382513617650735139001) (51830923299199166392004419872000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((27131701616906787382513617650735139001 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 51830923299199166392004419872000025000000) * (51830923299199166392004419872000025000000 : Int) = (61292582794638433835859076117650735139001 : Int) * 51830923299199166392004419872000025000000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082P04U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (61292582794638433835859076117650735139001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082P04LogArgument = N3.frac (61292582794638433835859076117650735139001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61292582794638433835859076117650735139001 : Int) * 51830923299199166392004419872000025000000 = (61292582794638433835859076117650735139001 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082P04U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082P04AtanArgument_exact : q11EdgeS005G014082P04U / q11EdgeS005G014082Y = q11EdgeS005G014082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G014082P04U = N3.frac (-5208810000077444501) (227664057987200005000) := by simp only [q11EdgeS005G014082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5208810000077444501 : Int) * 45532811597440001 * (247518587368750000000 : Int) = (-5208810000077444501 : Int) * 227664057987200005000 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P04U / q11EdgeS005G014082Y) = N3.frac (-5208810000077444501) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082P04AtanArgument = N3.frac (-5208810000077444501) (247518587368750000000) := by simp only [q11EdgeS005G014082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5208810000077444501 : Int) * 247518587368750000000 = (-5208810000077444501 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P04U / q11EdgeS005G014082Y) = q11EdgeS005G014082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082P04LogK : Int := 0
def q11EdgeS005G014082P04LogDown : Rat := ((1300225872691 : Rat) / 1099511627776)
def q11EdgeS005G014082P04LogUp : Rat := ((325056468173 : Rat) / 274877906944)
def q11EdgeS005G014082P04LogY : Rat := ((200714244915 : Rat) / 2399737500467)
theorem q11EdgeS005G014082P04LogK_exact : logRed q11EdgeS005G014082P04LogArgument = q11EdgeS005G014082P04LogK := by
  have hBridge1 : q11EdgeS005G014082P04LogArgument = N3.frac (61292582794638433835859076117650735139001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830923299199166392004419872000025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-14887515085952141630652922260770939138999 : Int) * 61292582794638433835859076117650735139001 + (17605209263680031797451942853312144353021 : Int) * 51830923299199166392004419872000025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082P04LogArgument.num = (61292582794638433835859076117650735139001 : Int) ∧ q11EdgeS005G014082P04LogArgument.den = (51830923299199166392004419872000025000000 : Nat) := N3.canonical hInt2 (-14887515085952141630652922260770939138999) (17605209263680031797451942853312144353021) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 61292582794638433835859076117650735139001 := by decide +kernel
  have hInt6 : (61292582794638433835859076117650735139001 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 61292582794638433835859076117650735139001 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (61292582794638433835859076117650735139001 : Int) * 1 * (51830923299199166392004419872000025000000 : Int) = (61292582794638433835859076117650735139001 : Int) * 51830923299199166392004419872000025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P04LogArgument / pow2z (0 : Int)) = N3.frac (61292582794638433835859076117650735139001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (61292582794638433835859076117650735139001 : Int) * 3 ≤ (4 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G014082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 51830923299199166392004419872000025000000 ≤ (61292582794638433835859076117650735139001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G014082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 61292582794638433835859076117650735139001 : Int) - (Nat.log2 51830923299199166392004419872000025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G014082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G014082P04LogDown_exact : rdn (q11EdgeS005G014082P04LogArgument / pow2z q11EdgeS005G014082P04LogK) = q11EdgeS005G014082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G014082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P04LogArgument = N3.frac (61292582794638433835859076117650735139001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61292582794638433835859076117650735139001 : Int) * 1 * (51830923299199166392004419872000025000000 : Int) = (61292582794638433835859076117650735139001 : Int) * 51830923299199166392004419872000025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P04LogArgument / pow2z q11EdgeS005G014082P04LogK) = N3.frac (61292582794638433835859076117650735139001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51830923299199166392004419872000025000000 : Nat) := by decide +kernel
  have hInt17 : (1300225872691 : Int) * 51830923299199166392004419872000025000000 ≤ (61292582794638433835859076117650735139001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (61292582794638433835859076117650735139001 : Int) * 1099511627776 < ((1300225872691 : Int)+1) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082P04LogArgument / pow2z q11EdgeS005G014082P04LogK)) = N3.frac (1300225872691) 1099511627776 := root129_rdn_cert (1300225872691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P04LogDown = N3.frac (1300225872691) (1099511627776) := by simp only [q11EdgeS005G014082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1300225872691 : Int) * 1099511627776 = (1300225872691 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082P04LogArgument / pow2z q11EdgeS005G014082P04LogK)) = q11EdgeS005G014082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P04LogUp_exact : rup (q11EdgeS005G014082P04LogArgument / pow2z q11EdgeS005G014082P04LogK) = q11EdgeS005G014082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G014082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P04LogArgument = N3.frac (61292582794638433835859076117650735139001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61292582794638433835859076117650735139001 : Int) * 1 * (51830923299199166392004419872000025000000 : Int) = (61292582794638433835859076117650735139001 : Int) * 51830923299199166392004419872000025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P04LogArgument / pow2z q11EdgeS005G014082P04LogK) = N3.frac (61292582794638433835859076117650735139001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51830923299199166392004419872000025000000 : Nat) := by decide +kernel
  have hInt17 : ((1300225872692 : Int)-1) * 51830923299199166392004419872000025000000 < (61292582794638433835859076117650735139001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (61292582794638433835859076117650735139001 : Int) * 1099511627776 ≤ (1300225872692 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082P04LogArgument / pow2z q11EdgeS005G014082P04LogK)) = N3.frac (1300225872692) 1099511627776 := root129_rup_cert (1300225872692 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P04LogUp = N3.frac (325056468173) (274877906944) := by simp only [q11EdgeS005G014082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1300225872692 : Int) * 274877906944 = (325056468173 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082P04LogArgument / pow2z q11EdgeS005G014082P04LogK)) = q11EdgeS005G014082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P04LogY_exact : logCoordinate q11EdgeS005G014082P04LogDown = q11EdgeS005G014082P04LogY := by
  have hBridge1 : q11EdgeS005G014082P04LogDown = N3.frac (1300225872691) (1099511627776) := by simp only [q11EdgeS005G014082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1300225872691 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (200714244915 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082P04LogDown - (1 : Rat)) = N3.frac (200714244915) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1300225872691 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2399737500467 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P04LogDown + (1 : Rat)) = N3.frac (2399737500467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (200714244915 : Int) * 1099511627776 * (2399737500467 : Int) = (200714244915 : Int) * 1099511627776 * (2399737500467 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082P04LogDown - (1 : Rat)) / (q11EdgeS005G014082P04LogDown + (1 : Rat))) = N3.frac (200714244915) (2399737500467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082P04LogDown = ((q11EdgeS005G014082P04LogDown - (1 : Rat)) / (q11EdgeS005G014082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082P04LogDown = N3.frac (200714244915) (2399737500467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (200714244915 : Int) * 2399737500467 = (200714244915 : Int) * 2399737500467 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082P04LogDown = q11EdgeS005G014082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082P04LogH0 : Rat := ((488814316188866210552430143828929102837468622050516930476531321048214477645061840336693275752952135110306357917569590492788348 : Rat) / 487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573)
def q11EdgeS005G014082P04LogH1 : Rat := ((85041094931395175128364015580614896113032536222163169953504307000431898542267129299219131630373009037 : Rat) / 254051571566519135300475116631060007480125336512131497209656333519189847977201135972639410381653065671)
def q11EdgeS005G014082P04LogH2 : Rat := ((14779158066704856045151383978576924217961183019981642743400383444427058395488 : Rat) / 73526375685127829587396974258994753064096286580328699556023469173787155003065)
def q11EdgeS005G014082P04LogH3 : Rat := ((366790190202349015937272933713412396404290737825831 : Rat) / 2553557714942166292693757120705955146385293786517917)
def q11EdgeS005G014082P04LogH4 : Rat := ((63708716655629840507614004 : Rat) / 570115267043612877696590811)
def q11EdgeS005G014082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P04LogP1 : Rat := ((40286208111798603357225 : Rat) / 5758740071147604825218089)
def q11EdgeS005G014082P04LogP2 : Rat := ((1622978564027147590416257018226121040959700625 : Rat) / 33163087207041120684334508061116300602406412811921)
def q11EdgeS005G014082P04LogP3 : Rat := ((65383652191385722211157809035668824402352302820506398030055930765625 : Rat) / 190977599182150206720511621451934423543107237870983635210450569282564038969)
def q11EdgeS005G014082P04LogP4 : Rat := ((2634059419291622010620410947056512358598040632308000582665499905835171107748325289625390625 : Rat) / 1099790353101814438530195310091168863550326132087149338569940837745410597303901021526577534119710241)
def q11EdgeS005G014082P04LogP5 : Rat := ((106116265944425661213978550906458424543752597611370240066839719371870530874026326243702970735084566790727041015625 : Rat) / 6333406776268992312816335781377629142801233901100973453886341777113041482757163930414182271078707255412148238012146311749449)
def q11EdgeS005G014082P04LogP6 : Rat := ((4275021973884098954274520072427715524991845637044028154556990274245846814425427977730639219993813822860253420484060911688043398681640625 : Rat) / 36472443389378019306852644841299777292288131917276768747883001865709971930924513373500924874536860542681143421411216980357831269770882840474550582961)
theorem q11EdgeS005G014082P04LogH6_exact : hsum (q11EdgeS005G014082P04LogY ^ 2) 6 0 = q11EdgeS005G014082P04LogH6 := by
  have hBridge1 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge8 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082P04LogH5_exact : hsum (q11EdgeS005G014082P04LogY ^ 2) 5 1 = q11EdgeS005G014082P04LogH5 := by
  have hBridge1 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge8 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (40286208111798603357225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5758740071147604825218089 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH6)) = q11EdgeS005G014082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P04LogY ^ 2) 5 0 q11EdgeS005G014082P04LogH6 q11EdgeS005G014082P04LogH5 q11EdgeS005G014082P04LogH6_exact hBridge32
theorem q11EdgeS005G014082P04LogH4_exact : hsum (q11EdgeS005G014082P04LogY ^ 2) 4 2 = q11EdgeS005G014082P04LogH4 := by
  have hBridge1 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge8 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P04LogH4 = N3.frac (63708716655629840507614004) (570115267043612877696590811) := by simp only [q11EdgeS005G014082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63346140782623653077398979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (40286208111798603357225 : Int) * (1 : Int) * (63346140782623653077398979 : Int) = (40286208111798603357225 : Int) * 5758740071147604825218089 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH5) = N3.frac (40286208111798603357225) (63346140782623653077398979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63346140782623653077398979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (570115267043612877696590811 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63346140782623653077398979 + (40286208111798603357225 : Int) * 9) * (570115267043612877696590811 : Int) = (63708716655629840507614004 : Int) * 9 * 63346140782623653077398979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH5)) = N3.frac (63708716655629840507614004) (570115267043612877696590811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (570115267043612877696590811 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (570115267043612877696590811 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63708716655629840507614004 : Int) * 570115267043612877696590811 = (63708716655629840507614004 : Int) * 570115267043612877696590811 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH5)) = q11EdgeS005G014082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P04LogY ^ 2) 4 1 q11EdgeS005G014082P04LogH5 q11EdgeS005G014082P04LogH4 q11EdgeS005G014082P04LogH5_exact hBridge32
theorem q11EdgeS005G014082P04LogH3_exact : hsum (q11EdgeS005G014082P04LogY ^ 2) 3 3 = q11EdgeS005G014082P04LogH3 := by
  have hBridge1 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge8 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P04LogH3 = N3.frac (366790190202349015937272933713412396404290737825831) (2553557714942166292693757120705955146385293786517917) := by simp only [q11EdgeS005G014082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P04LogH4 = N3.frac (63708716655629840507614004) (570115267043612877696590811) := by simp only [q11EdgeS005G014082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (570115267043612877696590811 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (364793959277452327527679588672279306626470540931131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (40286208111798603357225 : Int) * (63708716655629840507614004 : Int) * (364793959277452327527679588672279306626470540931131 : Int) = (285175846413812629941906434447584253974313842100 : Int) * 5758740071147604825218089 * 570115267043612877696590811 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH4) = N3.frac (285175846413812629941906434447584253974313842100) (364793959277452327527679588672279306626470540931131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (364793959277452327527679588672279306626470540931131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2553557714942166292693757120705955146385293786517917 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 364793959277452327527679588672279306626470540931131 + (285175846413812629941906434447584253974313842100 : Int) * 7) * (2553557714942166292693757120705955146385293786517917 : Int) = (366790190202349015937272933713412396404290737825831 : Int) * 7 * 364793959277452327527679588672279306626470540931131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH4)) = N3.frac (366790190202349015937272933713412396404290737825831) (2553557714942166292693757120705955146385293786517917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2553557714942166292693757120705955146385293786517917 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2553557714942166292693757120705955146385293786517917 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (366790190202349015937272933713412396404290737825831 : Int) * 2553557714942166292693757120705955146385293786517917 = (366790190202349015937272933713412396404290737825831 : Int) * 2553557714942166292693757120705955146385293786517917 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH4)) = q11EdgeS005G014082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P04LogY ^ 2) 3 2 q11EdgeS005G014082P04LogH4 q11EdgeS005G014082P04LogH3 q11EdgeS005G014082P04LogH4_exact hBridge32
theorem q11EdgeS005G014082P04LogH2_exact : hsum (q11EdgeS005G014082P04LogY ^ 2) 2 4 = q11EdgeS005G014082P04LogH2 := by
  have hBridge1 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge8 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P04LogH2 = N3.frac (14779158066704856045151383978576924217961183019981642743400383444427058395488) (73526375685127829587396974258994753064096286580328699556023469173787155003065) := by simp only [q11EdgeS005G014082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P04LogH3 = N3.frac (366790190202349015937272933713412396404290737825831) (2553557714942166292693757120705955146385293786517917) := by simp only [q11EdgeS005G014082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2553557714942166292693757120705955146385293786517917 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14705275137025565917479394851798950612819257316065739911204693834757431000613 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (40286208111798603357225 : Int) * (366790190202349015937272933713412396404290737825831 : Int) * (14705275137025565917479394851798950612819257316065739911204693834757431000613 : Int) = (14776585935858025534397825355594721028385140783180566439137921933925478975 : Int) * 5758740071147604825218089 * 2553557714942166292693757120705955146385293786517917 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH3) = N3.frac (14776585935858025534397825355594721028385140783180566439137921933925478975) (14705275137025565917479394851798950612819257316065739911204693834757431000613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14705275137025565917479394851798950612819257316065739911204693834757431000613 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (73526375685127829587396974258994753064096286580328699556023469173787155003065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14705275137025565917479394851798950612819257316065739911204693834757431000613 + (14776585935858025534397825355594721028385140783180566439137921933925478975 : Int) * 5) * (73526375685127829587396974258994753064096286580328699556023469173787155003065 : Int) = (14779158066704856045151383978576924217961183019981642743400383444427058395488 : Int) * 5 * 14705275137025565917479394851798950612819257316065739911204693834757431000613 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH3)) = N3.frac (14779158066704856045151383978576924217961183019981642743400383444427058395488) (73526375685127829587396974258994753064096286580328699556023469173787155003065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73526375685127829587396974258994753064096286580328699556023469173787155003065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (73526375685127829587396974258994753064096286580328699556023469173787155003065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14779158066704856045151383978576924217961183019981642743400383444427058395488 : Int) * 73526375685127829587396974258994753064096286580328699556023469173787155003065 = (14779158066704856045151383978576924217961183019981642743400383444427058395488 : Int) * 73526375685127829587396974258994753064096286580328699556023469173787155003065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH3)) = q11EdgeS005G014082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P04LogY ^ 2) 2 3 q11EdgeS005G014082P04LogH3 q11EdgeS005G014082P04LogH2 q11EdgeS005G014082P04LogH3_exact hBridge32
theorem q11EdgeS005G014082P04LogH1_exact : hsum (q11EdgeS005G014082P04LogY ^ 2) 1 5 = q11EdgeS005G014082P04LogH1 := by
  have hBridge1 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge8 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P04LogH1 = N3.frac (85041094931395175128364015580614896113032536222163169953504307000431898542267129299219131630373009037) (254051571566519135300475116631060007480125336512131497209656333519189847977201135972639410381653065671) := by simp only [q11EdgeS005G014082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P04LogH2 = N3.frac (14779158066704856045151383978576924217961183019981642743400383444427058395488) (73526375685127829587396974258994753064096286580328699556023469173787155003065) := by simp only [q11EdgeS005G014082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (73526375685127829587396974258994753064096286580328699556023469173787155003065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84683857188839711766825038877020002493375112170710499069885444506396615992400378657546470127217688557 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (40286208111798603357225 : Int) * (14779158066704856045151383978576924217961183019981642743400383444427058395488 : Int) * (84683857188839711766825038877020002493375112170710499069885444506396615992400378657546470127217688557 : Int) = (119079247518487787179658901198297873219141350484223627872954164678427516622250213890887167718440160 : Int) * 5758740071147604825218089 * 73526375685127829587396974258994753064096286580328699556023469173787155003065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH2) = N3.frac (119079247518487787179658901198297873219141350484223627872954164678427516622250213890887167718440160) (84683857188839711766825038877020002493375112170710499069885444506396615992400378657546470127217688557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (84683857188839711766825038877020002493375112170710499069885444506396615992400378657546470127217688557 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (254051571566519135300475116631060007480125336512131497209656333519189847977201135972639410381653065671 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 84683857188839711766825038877020002493375112170710499069885444506396615992400378657546470127217688557 + (119079247518487787179658901198297873219141350484223627872954164678427516622250213890887167718440160 : Int) * 3) * (254051571566519135300475116631060007480125336512131497209656333519189847977201135972639410381653065671 : Int) = (85041094931395175128364015580614896113032536222163169953504307000431898542267129299219131630373009037 : Int) * 3 * 84683857188839711766825038877020002493375112170710499069885444506396615992400378657546470127217688557 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH2)) = N3.frac (85041094931395175128364015580614896113032536222163169953504307000431898542267129299219131630373009037) (254051571566519135300475116631060007480125336512131497209656333519189847977201135972639410381653065671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (254051571566519135300475116631060007480125336512131497209656333519189847977201135972639410381653065671 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (254051571566519135300475116631060007480125336512131497209656333519189847977201135972639410381653065671 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (85041094931395175128364015580614896113032536222163169953504307000431898542267129299219131630373009037 : Int) * 254051571566519135300475116631060007480125336512131497209656333519189847977201135972639410381653065671 = (85041094931395175128364015580614896113032536222163169953504307000431898542267129299219131630373009037 : Int) * 254051571566519135300475116631060007480125336512131497209656333519189847977201135972639410381653065671 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH2)) = q11EdgeS005G014082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P04LogY ^ 2) 1 4 q11EdgeS005G014082P04LogH2 q11EdgeS005G014082P04LogH1 q11EdgeS005G014082P04LogH2_exact hBridge32
theorem q11EdgeS005G014082P04LogH0_exact : hsum (q11EdgeS005G014082P04LogY ^ 2) 0 6 = q11EdgeS005G014082P04LogH0 := by
  have hBridge1 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge8 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P04LogH0 = N3.frac (488814316188866210552430143828929102837468622050516930476531321048214477645061840336693275752952135110306357917569590492788348) (487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573) := by simp only [q11EdgeS005G014082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P04LogH1 = N3.frac (85041094931395175128364015580614896113032536222163169953504307000431898542267129299219131630373009037) (254051571566519135300475116631060007480125336512131497209656333519189847977201135972639410381653065671) := by simp only [q11EdgeS005G014082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (254051571566519135300475116631060007480125336512131497209656333519189847977201135972639410381653065671 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (40286208111798603357225 : Int) * (85041094931395175128364015580614896113032536222163169953504307000431898542267129299219131630373009037 : Int) * (487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 : Int) = (1141994416153802465572288662851658841773611665741974527283004210510283472760217694801240879891676443570943590634324488080775 : Int) * 5758740071147604825218089 * 254051571566519135300475116631060007480125336512131497209656333519189847977201135972639410381653065671 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH1) = N3.frac (1141994416153802465572288662851658841773611665741974527283004210510283472760217694801240879891676443570943590634324488080775) (487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 + (1141994416153802465572288662851658841773611665741974527283004210510283472760217694801240879891676443570943590634324488080775 : Int) * 1) * (487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 : Int) = (488814316188866210552430143828929102837468622050516930476531321048214477645061840336693275752952135110306357917569590492788348 : Int) * 1 * 487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH1)) = N3.frac (488814316188866210552430143828929102837468622050516930476531321048214477645061840336693275752952135110306357917569590492788348) (487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (488814316188866210552430143828929102837468622050516930476531321048214477645061840336693275752952135110306357917569590492788348 : Int) * 487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 = (488814316188866210552430143828929102837468622050516930476531321048214477645061840336693275752952135110306357917569590492788348 : Int) * 487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P04LogY ^ 2) * q11EdgeS005G014082P04LogH1)) = q11EdgeS005G014082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P04LogY ^ 2) 0 5 q11EdgeS005G014082P04LogH1 q11EdgeS005G014082P04LogH0 q11EdgeS005G014082P04LogH1_exact hBridge32
theorem q11EdgeS005G014082P04LogP0_exact : (q11EdgeS005G014082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P04LogP0 := by
  have hBridge1 : q11EdgeS005G014082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082P04LogP1_exact : (q11EdgeS005G014082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P04LogP1 := by
  have hBridge1 : q11EdgeS005G014082P04LogP1 = N3.frac (40286208111798603357225) (5758740071147604825218089) := by simp only [q11EdgeS005G014082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge10 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (40286208111798603357225 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 1 * 5758740071147604825218089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P04LogP0 * (q11EdgeS005G014082P04LogY ^ 2)) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40286208111798603357225 : Int) * 5758740071147604825218089 = (40286208111798603357225 : Int) * 5758740071147604825218089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P04LogP0 * (q11EdgeS005G014082P04LogY ^ 2)) = q11EdgeS005G014082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P04LogY ^ 2) 0 q11EdgeS005G014082P04LogP0 q11EdgeS005G014082P04LogP1 q11EdgeS005G014082P04LogP0_exact hBridge19
theorem q11EdgeS005G014082P04LogP2_exact : (q11EdgeS005G014082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P04LogP2 := by
  have hBridge1 : q11EdgeS005G014082P04LogP2 = N3.frac (1622978564027147590416257018226121040959700625) (33163087207041120684334508061116300602406412811921) := by simp only [q11EdgeS005G014082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P04LogP1 = N3.frac (40286208111798603357225) (5758740071147604825218089) := by simp only [q11EdgeS005G014082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge10 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge9.trans hBridge8
  have hInt11 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33163087207041120684334508061116300602406412811921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40286208111798603357225 : Int) * (40286208111798603357225 : Int) * (33163087207041120684334508061116300602406412811921 : Int) = (1622978564027147590416257018226121040959700625 : Int) * 5758740071147604825218089 * 5758740071147604825218089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P04LogP1 * (q11EdgeS005G014082P04LogY ^ 2)) = N3.frac (1622978564027147590416257018226121040959700625) (33163087207041120684334508061116300602406412811921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33163087207041120684334508061116300602406412811921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33163087207041120684334508061116300602406412811921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1622978564027147590416257018226121040959700625 : Int) * 33163087207041120684334508061116300602406412811921 = (1622978564027147590416257018226121040959700625 : Int) * 33163087207041120684334508061116300602406412811921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P04LogP1 * (q11EdgeS005G014082P04LogY ^ 2)) = q11EdgeS005G014082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P04LogY ^ 2) 1 q11EdgeS005G014082P04LogP1 q11EdgeS005G014082P04LogP2 q11EdgeS005G014082P04LogP1_exact hBridge19
theorem q11EdgeS005G014082P04LogP3_exact : (q11EdgeS005G014082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P04LogP3 := by
  have hBridge1 : q11EdgeS005G014082P04LogP3 = N3.frac (65383652191385722211157809035668824402352302820506398030055930765625) (190977599182150206720511621451934423543107237870983635210450569282564038969) := by simp only [q11EdgeS005G014082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P04LogP2 = N3.frac (1622978564027147590416257018226121040959700625) (33163087207041120684334508061116300602406412811921) := by simp only [q11EdgeS005G014082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge10 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge9.trans hBridge8
  have hInt11 : (33163087207041120684334508061116300602406412811921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (190977599182150206720511621451934423543107237870983635210450569282564038969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1622978564027147590416257018226121040959700625 : Int) * (40286208111798603357225 : Int) * (190977599182150206720511621451934423543107237870983635210450569282564038969 : Int) = (65383652191385722211157809035668824402352302820506398030055930765625 : Int) * 33163087207041120684334508061116300602406412811921 * 5758740071147604825218089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P04LogP2 * (q11EdgeS005G014082P04LogY ^ 2)) = N3.frac (65383652191385722211157809035668824402352302820506398030055930765625) (190977599182150206720511621451934423543107237870983635210450569282564038969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (190977599182150206720511621451934423543107237870983635210450569282564038969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (190977599182150206720511621451934423543107237870983635210450569282564038969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (65383652191385722211157809035668824402352302820506398030055930765625 : Int) * 190977599182150206720511621451934423543107237870983635210450569282564038969 = (65383652191385722211157809035668824402352302820506398030055930765625 : Int) * 190977599182150206720511621451934423543107237870983635210450569282564038969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P04LogP2 * (q11EdgeS005G014082P04LogY ^ 2)) = q11EdgeS005G014082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P04LogY ^ 2) 2 q11EdgeS005G014082P04LogP2 q11EdgeS005G014082P04LogP3 q11EdgeS005G014082P04LogP2_exact hBridge19
theorem q11EdgeS005G014082P04LogP4_exact : (q11EdgeS005G014082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P04LogP4 := by
  have hBridge1 : q11EdgeS005G014082P04LogP4 = N3.frac (2634059419291622010620410947056512358598040632308000582665499905835171107748325289625390625) (1099790353101814438530195310091168863550326132087149338569940837745410597303901021526577534119710241) := by simp only [q11EdgeS005G014082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P04LogP3 = N3.frac (65383652191385722211157809035668824402352302820506398030055930765625) (190977599182150206720511621451934423543107237870983635210450569282564038969) := by simp only [q11EdgeS005G014082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge10 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge9.trans hBridge8
  have hInt11 : (190977599182150206720511621451934423543107237870983635210450569282564038969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1099790353101814438530195310091168863550326132087149338569940837745410597303901021526577534119710241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65383652191385722211157809035668824402352302820506398030055930765625 : Int) * (40286208111798603357225 : Int) * (1099790353101814438530195310091168863550326132087149338569940837745410597303901021526577534119710241 : Int) = (2634059419291622010620410947056512358598040632308000582665499905835171107748325289625390625 : Int) * 190977599182150206720511621451934423543107237870983635210450569282564038969 * 5758740071147604825218089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P04LogP3 * (q11EdgeS005G014082P04LogY ^ 2)) = N3.frac (2634059419291622010620410947056512358598040632308000582665499905835171107748325289625390625) (1099790353101814438530195310091168863550326132087149338569940837745410597303901021526577534119710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1099790353101814438530195310091168863550326132087149338569940837745410597303901021526577534119710241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1099790353101814438530195310091168863550326132087149338569940837745410597303901021526577534119710241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2634059419291622010620410947056512358598040632308000582665499905835171107748325289625390625 : Int) * 1099790353101814438530195310091168863550326132087149338569940837745410597303901021526577534119710241 = (2634059419291622010620410947056512358598040632308000582665499905835171107748325289625390625 : Int) * 1099790353101814438530195310091168863550326132087149338569940837745410597303901021526577534119710241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P04LogP3 * (q11EdgeS005G014082P04LogY ^ 2)) = q11EdgeS005G014082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P04LogY ^ 2) 3 q11EdgeS005G014082P04LogP3 q11EdgeS005G014082P04LogP4 q11EdgeS005G014082P04LogP3_exact hBridge19
theorem q11EdgeS005G014082P04LogP5_exact : (q11EdgeS005G014082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P04LogP5 := by
  have hBridge1 : q11EdgeS005G014082P04LogP5 = N3.frac (106116265944425661213978550906458424543752597611370240066839719371870530874026326243702970735084566790727041015625) (6333406776268992312816335781377629142801233901100973453886341777113041482757163930414182271078707255412148238012146311749449) := by simp only [q11EdgeS005G014082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P04LogP4 = N3.frac (2634059419291622010620410947056512358598040632308000582665499905835171107748325289625390625) (1099790353101814438530195310091168863550326132087149338569940837745410597303901021526577534119710241) := by simp only [q11EdgeS005G014082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge10 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge9.trans hBridge8
  have hInt11 : (1099790353101814438530195310091168863550326132087149338569940837745410597303901021526577534119710241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6333406776268992312816335781377629142801233901100973453886341777113041482757163930414182271078707255412148238012146311749449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2634059419291622010620410947056512358598040632308000582665499905835171107748325289625390625 : Int) * (40286208111798603357225 : Int) * (6333406776268992312816335781377629142801233901100973453886341777113041482757163930414182271078707255412148238012146311749449 : Int) = (106116265944425661213978550906458424543752597611370240066839719371870530874026326243702970735084566790727041015625 : Int) * 1099790353101814438530195310091168863550326132087149338569940837745410597303901021526577534119710241 * 5758740071147604825218089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P04LogP4 * (q11EdgeS005G014082P04LogY ^ 2)) = N3.frac (106116265944425661213978550906458424543752597611370240066839719371870530874026326243702970735084566790727041015625) (6333406776268992312816335781377629142801233901100973453886341777113041482757163930414182271078707255412148238012146311749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6333406776268992312816335781377629142801233901100973453886341777113041482757163930414182271078707255412148238012146311749449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6333406776268992312816335781377629142801233901100973453886341777113041482757163930414182271078707255412148238012146311749449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (106116265944425661213978550906458424543752597611370240066839719371870530874026326243702970735084566790727041015625 : Int) * 6333406776268992312816335781377629142801233901100973453886341777113041482757163930414182271078707255412148238012146311749449 = (106116265944425661213978550906458424543752597611370240066839719371870530874026326243702970735084566790727041015625 : Int) * 6333406776268992312816335781377629142801233901100973453886341777113041482757163930414182271078707255412148238012146311749449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P04LogP4 * (q11EdgeS005G014082P04LogY ^ 2)) = q11EdgeS005G014082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P04LogY ^ 2) 4 q11EdgeS005G014082P04LogP4 q11EdgeS005G014082P04LogP5 q11EdgeS005G014082P04LogP4_exact hBridge19
theorem q11EdgeS005G014082P04LogP6_exact : (q11EdgeS005G014082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P04LogP6 := by
  have hBridge1 : q11EdgeS005G014082P04LogP6 = N3.frac (4275021973884098954274520072427715524991845637044028154556990274245846814425427977730639219993813822860253420484060911688043398681640625) (36472443389378019306852644841299777292288131917276768747883001865709971930924513373500924874536860542681143421411216980357831269770882840474550582961) := by simp only [q11EdgeS005G014082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P04LogP5 = N3.frac (106116265944425661213978550906458424543752597611370240066839719371870530874026326243702970735084566790727041015625) (6333406776268992312816335781377629142801233901100973453886341777113041482757163930414182271078707255412148238012146311749449) := by simp only [q11EdgeS005G014082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge10 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge9.trans hBridge8
  have hInt11 : (6333406776268992312816335781377629142801233901100973453886341777113041482757163930414182271078707255412148238012146311749449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (36472443389378019306852644841299777292288131917276768747883001865709971930924513373500924874536860542681143421411216980357831269770882840474550582961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (106116265944425661213978550906458424543752597611370240066839719371870530874026326243702970735084566790727041015625 : Int) * (40286208111798603357225 : Int) * (36472443389378019306852644841299777292288131917276768747883001865709971930924513373500924874536860542681143421411216980357831269770882840474550582961 : Int) = (4275021973884098954274520072427715524991845637044028154556990274245846814425427977730639219993813822860253420484060911688043398681640625 : Int) * 6333406776268992312816335781377629142801233901100973453886341777113041482757163930414182271078707255412148238012146311749449 * 5758740071147604825218089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P04LogP5 * (q11EdgeS005G014082P04LogY ^ 2)) = N3.frac (4275021973884098954274520072427715524991845637044028154556990274245846814425427977730639219993813822860253420484060911688043398681640625) (36472443389378019306852644841299777292288131917276768747883001865709971930924513373500924874536860542681143421411216980357831269770882840474550582961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36472443389378019306852644841299777292288131917276768747883001865709971930924513373500924874536860542681143421411216980357831269770882840474550582961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (36472443389378019306852644841299777292288131917276768747883001865709971930924513373500924874536860542681143421411216980357831269770882840474550582961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4275021973884098954274520072427715524991845637044028154556990274245846814425427977730639219993813822860253420484060911688043398681640625 : Int) * 36472443389378019306852644841299777292288131917276768747883001865709971930924513373500924874536860542681143421411216980357831269770882840474550582961 = (4275021973884098954274520072427715524991845637044028154556990274245846814425427977730639219993813822860253420484060911688043398681640625 : Int) * 36472443389378019306852644841299777292288131917276768747883001865709971930924513373500924874536860542681143421411216980357831269770882840474550582961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P04LogP5 * (q11EdgeS005G014082P04LogY ^ 2)) = q11EdgeS005G014082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P04LogY ^ 2) 5 q11EdgeS005G014082P04LogP5 q11EdgeS005G014082P04LogP6 q11EdgeS005G014082P04LogP5_exact hBridge19
def q11EdgeS005G014082P04LogPositive : QI := ⟨((46089298487 : Rat) / 274877906944), ((92178596975 : Rat) / 549755813888)⟩
theorem q11EdgeS005G014082P04LogPositive_exact : logPos q11EdgeS005G014082P04LogArgument q11EdgeS005G014082P04LogK = q11EdgeS005G014082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082P04LogArgument q11EdgeS005G014082P04LogK q11EdgeS005G014082P04LogDown q11EdgeS005G014082P04LogUp q11EdgeS005G014082P04LogY q11EdgeS005G014082P04LogH0 q11EdgeS005G014082P04LogP6 q11EdgeS005G014082P04LogPositive
    q11EdgeS005G014082P04LogDown_exact q11EdgeS005G014082P04LogUp_exact q11EdgeS005G014082P04LogY_exact q11EdgeS005G014082P04LogH0_exact q11EdgeS005G014082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P04LogDown = N3.frac (1300225872691) (1099511627776) := by simp only [q11EdgeS005G014082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P04LogUp = N3.frac (325056468173) (274877906944) := by simp only [q11EdgeS005G014082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P04LogY = N3.frac (200714244915) (2399737500467) := by simp only [q11EdgeS005G014082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082P04LogH0 = N3.frac (488814316188866210552430143828929102837468622050516930476531321048214477645061840336693275752952135110306357917569590492788348) (487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573) := by simp only [q11EdgeS005G014082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P04LogP6 = N3.frac (4275021973884098954274520072427715524991845637044028154556990274245846814425427977730639219993813822860253420484060911688043398681640625) (36472443389378019306852644841299777292288131917276768747883001865709971930924513373500924874536860542681143421411216980357831269770882840474550582961) := by simp only [q11EdgeS005G014082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1300225872691 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2399737500467 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2399737500467 ≤ (200714244915 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G014082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (200714244915 : Int) * (488814316188866210552430143828929102837468622050516930476531321048214477645061840336693275752952135110306357917569590492788348 : Int) * (1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591 : Int) = (98111996377490341980988421336908351809090898444875024686020535232539815189499734661659680210711665880802200863748712167725776021730250420 : Int) * 2399737500467 * 487672321772712408086857855166077443995695010384774955949248316837704194172301622641892034873060458666735414326935266004707573 := by decide +kernel
  have hBridge21 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogH0) = N3.frac (98111996377490341980988421336908351809090898444875024686020535232539815189499734661659680210711665880802200863748712167725776021730250420) (1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (98111996377490341980988421336908351809090898444875024686020535232539815189499734661659680210711665880802200863748712167725776021730250420 : Int) * (1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591 : Int) = (196223992754980683961976842673816703618181796889750049372041070465079630378999469323319360421423331761604401727497424335451552043460500840 : Int) * 1 * 1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogH0)) = N3.frac (196223992754980683961976842673816703618181796889750049372041070465079630378999469323319360421423331761604401727497424335451552043460500840) (1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (36472443389378019306852644841299777292288131917276768747883001865709971930924513373500924874536860542681143421411216980357831269770882840474550582961 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (87524290135150165669217833816148809450839286962334517448491136194975545637873521303383423451533831292951004284670894286200489446568911163376299116079987859742787 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (200714244915 : Int) * (4275021973884098954274520072427715524991845637044028154556990274245846814425427977730639219993813822860253420484060911688043398681640625 : Int) * (87524290135150165669217833816148809450839286962334517448491136194975545637873521303383423451533831292951004284670894286200489446568911163376299116079987859742787 : Int) = (858057807483179771332351407961340032517161108571529263651907219230253914432157906125920686301342912426485330858004279682332128800135804520263671875 : Int) * 2399737500467 * 36472443389378019306852644841299777292288131917276768747883001865709971930924513373500924874536860542681143421411216980357831269770882840474550582961 := by decide +kernel
  have hBridge31 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogP6) = N3.frac (858057807483179771332351407961340032517161108571529263651907219230253914432157906125920686301342912426485330858004279682332128800135804520263671875) (87524290135150165669217833816148809450839286962334517448491136194975545637873521303383423451533831292951004284670894286200489446568911163376299116079987859742787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2399737500467 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (200714244915 : Int) * (200714244915 : Int) * (5758740071147604825218089 : Int) = (40286208111798603357225 : Int) * 2399737500467 * 2399737500467 := by decide +kernel
  have hBridge36 : (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) = N3.frac (40286208111798603357225) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G014082P04LogY ^ 2) = (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogY) := pow_two q11EdgeS005G014082P04LogY
  have hBridge38 : (q11EdgeS005G014082P04LogY ^ 2) = N3.frac (40286208111798603357225) (5758740071147604825218089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5758740071147604825218089 - (40286208111798603357225 : Int) * 1) * (5758740071147604825218089 : Int) = (5718453863035806221860864 : Int) * 1 * 5758740071147604825218089 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G014082P04LogY ^ 2)) = N3.frac (5718453863035806221860864) (5758740071147604825218089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (87524290135150165669217833816148809450839286962334517448491136194975545637873521303383423451533831292951004284670894286200489446568911163376299116079987859742787 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5758740071147604825218089 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (86911999647359590053933412561627170288434191051456798667151884824166229144419254083679053714125987680826752518102766696356934588525704461965316397795846612058112 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5718453863035806221860864 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (858057807483179771332351407961340032517161108571529263651907219230253914432157906125920686301342912426485330858004279682332128800135804520263671875 : Int) * 5758740071147604825218089 * (86911999647359590053933412561627170288434191051456798667151884824166229144419254083679053714125987680826752518102766696356934588525704461965316397795846612058112 : Int) = (858057807483179771332351407961340032517161108571529263651907219230253914432157906125920686301342912426485330858004279682332128800135804520263671875 : Int) * 87524290135150165669217833816148809450839286962334517448491136194975545637873521303383423451533831292951004284670894286200489446568911163376299116079987859742787 * (5718453863035806221860864 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogP6) / ((1 : Rat) - (q11EdgeS005G014082P04LogY ^ 2))) = N3.frac (858057807483179771332351407961340032517161108571529263651907219230253914432157906125920686301342912426485330858004279682332128800135804520263671875) (86911999647359590053933412561627170288434191051456798667151884824166229144419254083679053714125987680826752518102766696356934588525704461965316397795846612058112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (86911999647359590053933412561627170288434191051456798667151884824166229144419254083679053714125987680826752518102766696356934588525704461965316397795846612058112 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (43455999823679795026966706280813585144217095525728399333575942412083114572209627041839526857062993840413376259051383348178467294262852230982658198897923306029056 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (858057807483179771332351407961340032517161108571529263651907219230253914432157906125920686301342912426485330858004279682332128800135804520263671875 : Int) * (43455999823679795026966706280813585144217095525728399333575942412083114572209627041839526857062993840413376259051383348178467294262852230982658198897923306029056 : Int) = (858057807483179771332351407961340032517161108571529263651907219230253914432157906125920686301342912426485330858004279682332128800135804520263671875 : Int) * 1 * 86911999647359590053933412561627170288434191051456798667151884824166229144419254083679053714125987680826752518102766696356934588525704461965316397795846612058112 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogP6) / ((1 : Rat) - (q11EdgeS005G014082P04LogY ^ 2)))) = N3.frac (858057807483179771332351407961340032517161108571529263651907219230253914432157906125920686301342912426485330858004279682332128800135804520263671875) (43455999823679795026966706280813585144217095525728399333575942412083114572209627041839526857062993840413376259051383348178467294262852230982658198897923306029056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G014082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G014082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G014082P04LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G014082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((325056468173 : Int) * 1099511627776 - (1300225872691 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G014082P04LogUp - q11EdgeS005G014082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1300225872691 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1300225872691 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1300225872691 : Int) = (1 : Int) * 1099511627776 * (1300225872691 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G014082P04LogUp - q11EdgeS005G014082P04LogDown) / q11EdgeS005G014082P04LogDown) = N3.frac (1) (1300225872691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (43455999823679795026966706280813585144217095525728399333575942412083114572209627041839526857062993840413376259051383348178467294262852230982658198897923306029056 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((196223992754980683961976842673816703618181796889750049372041070465079630378999469323319360421423331761604401727497424335451552043460500840 : Int) * 43455999823679795026966706280813585144217095525728399333575942412083114572209627041839526857062993840413376259051383348178467294262852230982658198897923306029056 - (858057807483179771332351407961340032517161108571529263651907219230253914432157906125920686301342912426485330858004279682332128800135804520263671875 : Int) * 1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591) * (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) = (561048924694948601804702809969771292793197935795130785953221462694680712762201094218431059975547330158582507084669171184555184607313732439476418601146592814828505 : Int) * 1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591 * 43455999823679795026966706280813585144217095525728399333575942412083114572209627041839526857062993840413376259051383348178467294262852230982658198897923306029056 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogP6) / ((1 : Rat) - (q11EdgeS005G014082P04LogY ^ 2))))) = N3.frac (561048924694948601804702809969771292793197935795130785953221462694680712762201094218431059975547330158582507084669171184555184607313732439476418601146592814828505) (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G014082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((561048924694948601804702809969771292793197935795130785953221462694680712762201094218431059975547330158582507084669171184555184607313732439476418601146592814828505 : Int) * 1 + (0 : Int) * 3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312) * (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) = (561048924694948601804702809969771292793197935795130785953221462694680712762201094218431059975547330158582507084669171184555184607313732439476418601146592814828505 : Int) * 3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogP6) / ((1 : Rat) - (q11EdgeS005G014082P04LogY ^ 2))))) + ((q11EdgeS005G014082P04LogK : Rat) * L2.lo)) = N3.frac (561048924694948601804702809969771292793197935795130785953221462694680712762201094218431059975547330158582507084669171184555184607313732439476418601146592814828505) (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (43455999823679795026966706280813585144217095525728399333575942412083114572209627041839526857062993840413376259051383348178467294262852230982658198897923306029056 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((196223992754980683961976842673816703618181796889750049372041070465079630378999469323319360421423331761604401727497424335451552043460500840 : Int) * 43455999823679795026966706280813585144217095525728399333575942412083114572209627041839526857062993840413376259051383348178467294262852230982658198897923306029056 + (858057807483179771332351407961340032517161108571529263651907219230253914432157906125920686301342912426485330858004279682332128800135804520263671875 : Int) * 1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591) * (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) = (561048924695080742707055219654556474910023982160138428763941478201283106473962553321253612293090721944272913893182849925507317266384811587311639515042713420297255 : Int) * 1170285558497787416669192746788167388623177321329223460701949187155619132625761523843062244809954502715484210535749256394650708686285936591 * 43455999823679795026966706280813585144217095525728399333575942412083114572209627041839526857062993840413376259051383348178467294262852230982658198897923306029056 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogP6) / ((1 : Rat) - (q11EdgeS005G014082P04LogY ^ 2))))) = N3.frac (561048924695080742707055219654556474910023982160138428763941478201283106473962553321253612293090721944272913893182849925507317266384811587311639515042713420297255) (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1300225872691 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((561048924695080742707055219654556474910023982160138428763941478201283106473962553321253612293090721944272913893182849925507317266384811587311639515042713420297255 : Int) * 1300225872691 + (1 : Int) * 3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312) * (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) = (561048924697654227865828514678149183056289883202780486524053041983832002710653583049130492857315273152183877259281255238559693174261339542844859980380607681000487 : Int) * 3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 * 1300225872691 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogP6) / ((1 : Rat) - (q11EdgeS005G014082P04LogY ^ 2))))) + ((q11EdgeS005G014082P04LogUp - q11EdgeS005G014082P04LogDown) / q11EdgeS005G014082P04LogDown)) = N3.frac (561048924697654227865828514678149183056289883202780486524053041983832002710653583049130492857315273152183877259281255238559693174261339542844859980380607681000487) (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G014082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((561048924697654227865828514678149183056289883202780486524053041983832002710653583049130492857315273152183877259281255238559693174261339542844859980380607681000487 : Int) * 1 + (0 : Int) * 3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312) * (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Int) = (561048924697654227865828514678149183056289883202780486524053041983832002710653583049130492857315273152183877259281255238559693174261339542844859980380607681000487 : Int) * 3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogP6) / ((1 : Rat) - (q11EdgeS005G014082P04LogY ^ 2))))) + ((q11EdgeS005G014082P04LogUp - q11EdgeS005G014082P04LogDown) / q11EdgeS005G014082P04LogDown)) + ((q11EdgeS005G014082P04LogK : Rat) * L2.hi)) = N3.frac (561048924697654227865828514678149183056289883202780486524053041983832002710653583049130492857315273152183877259281255238559693174261339542844859980380607681000487) (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Nat) := by decide +kernel
  have hInt113 : (184357193948 : Int) * 3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 ≤ (561048924694948601804702809969771292793197935795130785953221462694680712762201094218431059975547330158582507084669171184555184607313732439476418601146592814828505 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (561048924694948601804702809969771292793197935795130785953221462694680712762201094218431059975547330158582507084669171184555184607313732439476418601146592814828505 : Int) * 1099511627776 < ((184357193948 : Int)+1) * 3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogP6) / ((1 : Rat) - (q11EdgeS005G014082P04LogY ^ 2))))) + ((q11EdgeS005G014082P04LogK : Rat) * L2.lo))) = N3.frac (184357193948) 1099511627776 := root129_rdn_cert (184357193948 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 : Nat) := by decide +kernel
  have hInt117 : ((184357193950 : Int)-1) * 3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 < (561048924697654227865828514678149183056289883202780486524053041983832002710653583049130492857315273152183877259281255238559693174261339542844859980380607681000487 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (561048924697654227865828514678149183056289883202780486524053041983832002710653583049130492857315273152183877259281255238559693174261339542844859980380607681000487 : Int) * 1099511627776 ≤ (184357193950 : Int) * 3346111986423344217076436383622646056104716355481086748685347565730399822060141282221643567993850525711829971946956517809741981658239621785664681315140094564237312 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogP6) / ((1 : Rat) - (q11EdgeS005G014082P04LogY ^ 2))))) + ((q11EdgeS005G014082P04LogUp - q11EdgeS005G014082P04LogDown) / q11EdgeS005G014082P04LogDown)) + ((q11EdgeS005G014082P04LogK : Rat) * L2.hi))) = N3.frac (184357193950) 1099511627776 := root129_rup_cert (184357193950 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G014082P04LogPositive.lo = N3.frac (46089298487) (274877906944) := by simp only [q11EdgeS005G014082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G014082P04LogPositive.hi = N3.frac (92178596975) (549755813888) := by simp only [q11EdgeS005G014082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (184357193948 : Int) * 274877906944 = (46089298487 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogP6) / ((1 : Rat) - (q11EdgeS005G014082P04LogY ^ 2))))) + ((q11EdgeS005G014082P04LogK : Rat) * L2.lo))) = q11EdgeS005G014082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (184357193950 : Int) * 549755813888 = (92178596975 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P04LogY * q11EdgeS005G014082P04LogP6) / ((1 : Rat) - (q11EdgeS005G014082P04LogY ^ 2))))) + ((q11EdgeS005G014082P04LogUp - q11EdgeS005G014082P04LogDown) / q11EdgeS005G014082P04LogDown)) + ((q11EdgeS005G014082P04LogK : Rat) * L2.hi))) = q11EdgeS005G014082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G014082P04LogValue : QI := ⟨((46089298487 : Rat) / 274877906944), ((92178596975 : Rat) / 549755813888)⟩
theorem q11EdgeS005G014082P04LogValue_exact : logI q11EdgeS005G014082P04LogArgument = q11EdgeS005G014082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082P04LogArgument q11EdgeS005G014082P04LogK q11EdgeS005G014082P04LogPositive q11EdgeS005G014082P04LogValue q11EdgeS005G014082P04LogK_exact q11EdgeS005G014082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P04LogArgument = N3.frac (61292582794638433835859076117650735139001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830923299199166392004419872000025000000 < (61292582794638433835859076117650735139001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P04LogPositive.lo = N3.frac (46089298487) (274877906944) := by simp only [q11EdgeS005G014082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082P04LogPositive.hi = N3.frac (92178596975) (549755813888) := by simp only [q11EdgeS005G014082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082P04LogValue.lo = N3.frac (46089298487) (274877906944) := by simp only [q11EdgeS005G014082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082P04LogValue.hi = N3.frac (92178596975) (549755813888) := by simp only [q11EdgeS005G014082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (46089298487 : Int) * 274877906944 = (46089298487 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082P04LogPositive.lo = q11EdgeS005G014082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (92178596975 : Int) * 549755813888 = (92178596975 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082P04LogPositive.hi = q11EdgeS005G014082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082P04AtanMagnitude : Rat := ((5208810000077444501 : Rat) / 247518587368750000000)
def q11EdgeS005G014082P04AtanReduced : Rat := ((5208810000077444501 : Rat) / 247518587368750000000)
def q11EdgeS005G014082P04AtanRatio : Rat := ((5208810000077444501 : Rat) / 247518587368750000000)
def q11EdgeS005G014082P04AtanDown : Rat := ((23138250839 : Rat) / 1099511627776)
def q11EdgeS005G014082P04AtanUp : Rat := ((2892281355 : Rat) / 137438953472)
def q11EdgeS005G014082P04AtanIndex : Nat := 0
theorem q11EdgeS005G014082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082P04AtanArgument = q11EdgeS005G014082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082P04AtanArgument = N3.frac (-5208810000077444501) (247518587368750000000) := by simp only [q11EdgeS005G014082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-5208810000077444501 : Int) * 1 < (0 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G014082P04AtanArgument) = N3.frac (5208810000077444501) (247518587368750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-5208810000077444501) (247518587368750000000))
  have hBridge8 : q11EdgeS005G014082P04AtanMagnitude = N3.frac (5208810000077444501) (247518587368750000000) := by simp only [q11EdgeS005G014082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5208810000077444501 : Int) * 247518587368750000000 = (5208810000077444501 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G014082P04AtanArgument) = q11EdgeS005G014082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G014082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082P04AtanMagnitude = q11EdgeS005G014082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G014082P04AtanMagnitude = N3.frac (5208810000077444501) (247518587368750000000) := by simp only [q11EdgeS005G014082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (5208810000077444501 : Int) * 1 ≤ (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P04AtanReduced = N3.frac (5208810000077444501) (247518587368750000000) := by simp only [q11EdgeS005G014082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5208810000077444501 : Int) * 247518587368750000000 = (5208810000077444501 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P04AtanMagnitude = q11EdgeS005G014082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P04AtanIndex_exact : atIdx q11EdgeS005G014082P04AtanReduced = q11EdgeS005G014082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G014082P04AtanReduced = N3.frac (5208810000077444501) (247518587368750000000) := by simp only [q11EdgeS005G014082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (5208810000077444501 : Int) * 8 < (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G014082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G014082P04AtanIndex]
theorem q11EdgeS005G014082P04AtanRatio_exact : (q11EdgeS005G014082P04AtanReduced - (q11EdgeS005G014082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082P04AtanReduced * ((q11EdgeS005G014082P04AtanIndex : Rat) / 4)) = q11EdgeS005G014082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G014082P04AtanReduced = N3.frac (5208810000077444501) (247518587368750000000) := by simp only [q11EdgeS005G014082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G014082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G014082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G014082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((5208810000077444501 : Int) * 1 - (0 : Int) * 247518587368750000000) * (247518587368750000000 : Int) = (5208810000077444501 : Int) * 247518587368750000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082P04AtanReduced - ((q11EdgeS005G014082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (5208810000077444501) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5208810000077444501 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 247518587368750000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P04AtanReduced * ((q11EdgeS005G014082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082P04AtanReduced * ((q11EdgeS005G014082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5208810000077444501 : Int) * 1 * (247518587368750000000 : Int) = (5208810000077444501 : Int) * 247518587368750000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082P04AtanReduced - ((q11EdgeS005G014082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P04AtanReduced * ((q11EdgeS005G014082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5208810000077444501) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082P04AtanRatio = N3.frac (5208810000077444501) (247518587368750000000) := by simp only [q11EdgeS005G014082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5208810000077444501 : Int) * 247518587368750000000 = (5208810000077444501 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082P04AtanReduced - ((q11EdgeS005G014082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P04AtanReduced * ((q11EdgeS005G014082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082P04AtanDown_exact : rdn q11EdgeS005G014082P04AtanRatio = q11EdgeS005G014082P04AtanDown := by
  have hBridge1 : q11EdgeS005G014082P04AtanRatio = N3.frac (5208810000077444501) (247518587368750000000) := by simp only [q11EdgeS005G014082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (247518587368750000000 : Nat) := by decide +kernel
  have hInt3 : (23138250839 : Int) * 247518587368750000000 ≤ (5208810000077444501 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5208810000077444501 : Int) * 1099511627776 < ((23138250839 : Int)+1) * 247518587368750000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082P04AtanRatio) = N3.frac (23138250839) 1099511627776 := root129_rdn_cert (23138250839 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23138250839 : Int) * 1099511627776 = (23138250839 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082P04AtanRatio) = q11EdgeS005G014082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082P04AtanUp_exact : rup q11EdgeS005G014082P04AtanRatio = q11EdgeS005G014082P04AtanUp := by
  have hBridge1 : q11EdgeS005G014082P04AtanRatio = N3.frac (5208810000077444501) (247518587368750000000) := by simp only [q11EdgeS005G014082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (247518587368750000000 : Nat) := by decide +kernel
  have hInt3 : ((23138250840 : Int)-1) * 247518587368750000000 < (5208810000077444501 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5208810000077444501 : Int) * 1099511627776 ≤ (23138250840 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082P04AtanRatio) = N3.frac (23138250840) 1099511627776 := root129_rup_cert (23138250840 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P04AtanUp = N3.frac (2892281355) (137438953472) := by simp only [q11EdgeS005G014082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23138250840 : Int) * 137438953472 = (2892281355 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082P04AtanRatio) = q11EdgeS005G014082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082P04AtanH0 : Rat := ((813288669497224360627889209403669502110094930754796032545664799018076417675779533513652383777496100467283988635104984816543 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G014082P04AtanH1 : Rat := ((224219063887607309995700887669963766725754599705036373865354276480993702424630622225054319278805457 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G014082P04AtanH2 : Rat := ((111276166649726082251324343520427807885563047828015406364725633958986928063 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G014082P04AtanH3 : Rat := ((13148985746059262179514448839606799790215029144765 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G014082P04AtanH4 : Rat := ((1208487782535811323993877 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G014082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P04AtanP1 : Rat := ((535378651888484203921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G014082P04AtanP2 : Rat := ((286630300897930750849471961759133111774241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G014082P04AtanP3 : Rat := ((153455744085124748794142097593607162757898900694699026758998961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G014082P04AtanP4 : Rat := ((82156929392838321796698439802314195309870502830066211435576464505244279586951126081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G014082P04AtanP5 : Rat := ((43985066101635163792810069175368916257010865223260536139631056385225686474394407962628118686611785563601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G014082P04AtanP6 : Rat := ((23548665392719299325282579713160990107841038817670853282908483989222813986285732130098553306355857065986154459503394799079521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G014082P04AtanH6_exact : hsum (-q11EdgeS005G014082P04AtanDown ^ 2) 6 0 = q11EdgeS005G014082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge8 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (-535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082P04AtanH5_exact : hsum (-q11EdgeS005G014082P04AtanDown ^ 2) 5 1 = q11EdgeS005G014082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge8 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (-535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-535378651888484203921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH6)) = q11EdgeS005G014082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P04AtanDown ^ 2) 5 0 q11EdgeS005G014082P04AtanH6 q11EdgeS005G014082P04AtanH5 q11EdgeS005G014082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b4f2dbe4ece2b76a : q11EdgeS005G014082P04AtanH4 = N3.frac (1208487782535811323993877) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanH4_exact : hsum (-q11EdgeS005G014082P04AtanDown ^ 2) 4 2 = q11EdgeS005G014082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge8 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (-535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P04AtanH4 = N3.frac (1208487782535811323993877) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b4f2dbe4ece2b76a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-535378651888484203921 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-48670786535316745811 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH5) = N3.frac (-48670786535316745811) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-48670786535316745811 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208487782535811323993877 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH5)) = N3.frac (1208487782535811323993877) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208487782535811323993877 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208487782535811323993877 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH5)) = q11EdgeS005G014082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P04AtanDown ^ 2) 4 1 q11EdgeS005G014082P04AtanH5 q11EdgeS005G014082P04AtanH4 q11EdgeS005G014082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_28b217f80d8be283 : q11EdgeS005G014082P04AtanH3 = N3.frac (13148985746059262179514448839606799790215029144765) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanH3_exact : hsum (-q11EdgeS005G014082P04AtanDown ^ 2) 3 3 = q11EdgeS005G014082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge8 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (-535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P04AtanH3 = N3.frac (13148985746059262179514448839606799790215029144765) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28b217f80d8be283
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P04AtanH4 = N3.frac (1208487782535811323993877) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b4f2dbe4ece2b76a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-535378651888484203921 : Int) * (1208487782535811323993877 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-646998559837726331244950691392483812623391717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH4) = N3.frac (-646998559837726331244950691392483812623391717) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-646998559837726331244950691392483812623391717 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13148985746059262179514448839606799790215029144765 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH4)) = N3.frac (13148985746059262179514448839606799790215029144765) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13148985746059262179514448839606799790215029144765 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13148985746059262179514448839606799790215029144765 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH4)) = q11EdgeS005G014082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P04AtanDown ^ 2) 3 2 q11EdgeS005G014082P04AtanH4 q11EdgeS005G014082P04AtanH3 q11EdgeS005G014082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8d717c3a7fceb27e : q11EdgeS005G014082P04AtanH2 = N3.frac (111276166649726082251324343520427807885563047828015406364725633958986928063) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanH2_exact : hsum (-q11EdgeS005G014082P04AtanDown ^ 2) 2 4 = q11EdgeS005G014082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge8 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (-535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P04AtanH2 = N3.frac (111276166649726082251324343520427807885563047828015406364725633958986928063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d717c3a7fceb27e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P04AtanH3 = N3.frac (13148985746059262179514448839606799790215029144765) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28b217f80d8be283
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-535378651888484203921 : Int) * (13148985746059262179514448839606799790215029144765 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-7039686262426102484679805275211722313687535029717599387111344489623565 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH3) = N3.frac (-7039686262426102484679805275211722313687535029717599387111344489623565) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-7039686262426102484679805275211722313687535029717599387111344489623565 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111276166649726082251324343520427807885563047828015406364725633958986928063 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH3)) = N3.frac (111276166649726082251324343520427807885563047828015406364725633958986928063) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111276166649726082251324343520427807885563047828015406364725633958986928063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111276166649726082251324343520427807885563047828015406364725633958986928063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH3)) = q11EdgeS005G014082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P04AtanDown ^ 2) 2 3 q11EdgeS005G014082P04AtanH3 q11EdgeS005G014082P04AtanH2 q11EdgeS005G014082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_856c7ce8f3d02aba : q11EdgeS005G014082P04AtanH1 = N3.frac (224219063887607309995700887669963766725754599705036373865354276480993702424630622225054319278805457) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanH1_exact : hsum (-q11EdgeS005G014082P04AtanDown ^ 2) 1 5 = q11EdgeS005G014082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge8 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (-535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P04AtanH1 = N3.frac (224219063887607309995700887669963766725754599705036373865354276480993702424630622225054319278805457) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_856c7ce8f3d02aba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P04AtanH2 = N3.frac (111276166649726082251324343520427807885563047828015406364725633958986928063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d717c3a7fceb27e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-535378651888484203921 : Int) * (111276166649726082251324343520427807885563047828015406364725633958986928063 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-59574884088248655776391477839205307529375142412166979085092340339368782336635527356699849535023 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH2) = N3.frac (-59574884088248655776391477839205307529375142412166979085092340339368782336635527356699849535023) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-59574884088248655776391477839205307529375142412166979085092340339368782336635527356699849535023 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224219063887607309995700887669963766725754599705036373865354276480993702424630622225054319278805457 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH2)) = N3.frac (224219063887607309995700887669963766725754599705036373865354276480993702424630622225054319278805457) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224219063887607309995700887669963766725754599705036373865354276480993702424630622225054319278805457 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224219063887607309995700887669963766725754599705036373865354276480993702424630622225054319278805457 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH2)) = q11EdgeS005G014082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P04AtanDown ^ 2) 1 4 q11EdgeS005G014082P04AtanH2 q11EdgeS005G014082P04AtanH1 q11EdgeS005G014082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b30379d565bbfd1d : q11EdgeS005G014082P04AtanH0 = N3.frac (813288669497224360627889209403669502110094930754796032545664799018076417675779533513652383777496100467283988635104984816543) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanH0_exact : hsum (-q11EdgeS005G014082P04AtanDown ^ 2) 0 6 = q11EdgeS005G014082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge8 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (-535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P04AtanH0 = N3.frac (813288669497224360627889209403669502110094930754796032545664799018076417675779533513652383777496100467283988635104984816543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b30379d565bbfd1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P04AtanH1 = N3.frac (224219063887607309995700887669963766725754599705036373865354276480993702424630622225054319278805457) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_856c7ce8f3d02aba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-535378651888484203921 : Int) * (224219063887607309995700887669963766725754599705036373865354276480993702424630622225054319278805457 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-120042100151845113725329777279238303762393986409373995992898292227583259525442794685902505747316435025510536310475596897 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH1) = N3.frac (-120042100151845113725329777279238303762393986409373995992898292227583259525442794685902505747316435025510536310475596897) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-120042100151845113725329777279238303762393986409373995992898292227583259525442794685902505747316435025510536310475596897 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813288669497224360627889209403669502110094930754796032545664799018076417675779533513652383777496100467283988635104984816543 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH1)) = N3.frac (813288669497224360627889209403669502110094930754796032545664799018076417675779533513652383777496100467283988635104984816543) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813288669497224360627889209403669502110094930754796032545664799018076417675779533513652383777496100467283988635104984816543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813288669497224360627889209403669502110094930754796032545664799018076417675779533513652383777496100467283988635104984816543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P04AtanDown ^ 2)) * q11EdgeS005G014082P04AtanH1)) = q11EdgeS005G014082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P04AtanDown ^ 2) 0 5 q11EdgeS005G014082P04AtanH1 q11EdgeS005G014082P04AtanH0 q11EdgeS005G014082P04AtanH1_exact hBridge33
theorem q11EdgeS005G014082P04AtanP0_exact : (q11EdgeS005G014082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G014082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_adad9816022c05a8 : q11EdgeS005G014082P04AtanP1 = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanP1_exact : (q11EdgeS005G014082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G014082P04AtanP1 = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_adad9816022c05a8
  have hBridge2 : q11EdgeS005G014082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge10 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (535378651888484203921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P04AtanP0 * (q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (535378651888484203921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (535378651888484203921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P04AtanP0 * (q11EdgeS005G014082P04AtanDown ^ 2)) = q11EdgeS005G014082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P04AtanDown ^ 2) 0 q11EdgeS005G014082P04AtanP0 q11EdgeS005G014082P04AtanP1 q11EdgeS005G014082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9b1c8392f1daab8d : q11EdgeS005G014082P04AtanP2 = N3.frac (286630300897930750849471961759133111774241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanP2_exact : (q11EdgeS005G014082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G014082P04AtanP2 = N3.frac (286630300897930750849471961759133111774241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b1c8392f1daab8d
  have hBridge2 : q11EdgeS005G014082P04AtanP1 = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_adad9816022c05a8
  have hBridge3 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge10 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (535378651888484203921 : Int) * (535378651888484203921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (286630300897930750849471961759133111774241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P04AtanP1 * (q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (286630300897930750849471961759133111774241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286630300897930750849471961759133111774241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (286630300897930750849471961759133111774241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P04AtanP1 * (q11EdgeS005G014082P04AtanDown ^ 2)) = q11EdgeS005G014082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P04AtanDown ^ 2) 1 q11EdgeS005G014082P04AtanP1 q11EdgeS005G014082P04AtanP2 q11EdgeS005G014082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c2c53921bc6e0f5 : q11EdgeS005G014082P04AtanP3 = N3.frac (153455744085124748794142097593607162757898900694699026758998961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanP3_exact : (q11EdgeS005G014082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G014082P04AtanP3 = N3.frac (153455744085124748794142097593607162757898900694699026758998961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c2c53921bc6e0f5
  have hBridge2 : q11EdgeS005G014082P04AtanP2 = N3.frac (286630300897930750849471961759133111774241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b1c8392f1daab8d
  have hBridge3 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge10 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286630300897930750849471961759133111774241 : Int) * (535378651888484203921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (153455744085124748794142097593607162757898900694699026758998961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P04AtanP2 * (q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (153455744085124748794142097593607162757898900694699026758998961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153455744085124748794142097593607162757898900694699026758998961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (153455744085124748794142097593607162757898900694699026758998961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P04AtanP2 * (q11EdgeS005G014082P04AtanDown ^ 2)) = q11EdgeS005G014082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P04AtanDown ^ 2) 2 q11EdgeS005G014082P04AtanP2 q11EdgeS005G014082P04AtanP3 q11EdgeS005G014082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8ee758d400a3b8d5 : q11EdgeS005G014082P04AtanP4 = N3.frac (82156929392838321796698439802314195309870502830066211435576464505244279586951126081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanP4_exact : (q11EdgeS005G014082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G014082P04AtanP4 = N3.frac (82156929392838321796698439802314195309870502830066211435576464505244279586951126081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ee758d400a3b8d5
  have hBridge2 : q11EdgeS005G014082P04AtanP3 = N3.frac (153455744085124748794142097593607162757898900694699026758998961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c2c53921bc6e0f5
  have hBridge3 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge10 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153455744085124748794142097593607162757898900694699026758998961 : Int) * (535378651888484203921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (82156929392838321796698439802314195309870502830066211435576464505244279586951126081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P04AtanP3 * (q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (82156929392838321796698439802314195309870502830066211435576464505244279586951126081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82156929392838321796698439802314195309870502830066211435576464505244279586951126081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (82156929392838321796698439802314195309870502830066211435576464505244279586951126081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P04AtanP3 * (q11EdgeS005G014082P04AtanDown ^ 2)) = q11EdgeS005G014082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P04AtanDown ^ 2) 3 q11EdgeS005G014082P04AtanP3 q11EdgeS005G014082P04AtanP4 q11EdgeS005G014082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7324fcdf7412941c : q11EdgeS005G014082P04AtanP5 = N3.frac (43985066101635163792810069175368916257010865223260536139631056385225686474394407962628118686611785563601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanP5_exact : (q11EdgeS005G014082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G014082P04AtanP5 = N3.frac (43985066101635163792810069175368916257010865223260536139631056385225686474394407962628118686611785563601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7324fcdf7412941c
  have hBridge2 : q11EdgeS005G014082P04AtanP4 = N3.frac (82156929392838321796698439802314195309870502830066211435576464505244279586951126081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ee758d400a3b8d5
  have hBridge3 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge10 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82156929392838321796698439802314195309870502830066211435576464505244279586951126081 : Int) * (535378651888484203921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (43985066101635163792810069175368916257010865223260536139631056385225686474394407962628118686611785563601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P04AtanP4 * (q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (43985066101635163792810069175368916257010865223260536139631056385225686474394407962628118686611785563601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43985066101635163792810069175368916257010865223260536139631056385225686474394407962628118686611785563601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (43985066101635163792810069175368916257010865223260536139631056385225686474394407962628118686611785563601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P04AtanP4 * (q11EdgeS005G014082P04AtanDown ^ 2)) = q11EdgeS005G014082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P04AtanDown ^ 2) 4 q11EdgeS005G014082P04AtanP4 q11EdgeS005G014082P04AtanP5 q11EdgeS005G014082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aee14001dcbcfab4 : q11EdgeS005G014082P04AtanP6 = N3.frac (23548665392719299325282579713160990107841038817670853282908483989222813986285732130098553306355857065986154459503394799079521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanP6_exact : (q11EdgeS005G014082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G014082P04AtanP6 = N3.frac (23548665392719299325282579713160990107841038817670853282908483989222813986285732130098553306355857065986154459503394799079521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aee14001dcbcfab4
  have hBridge2 : q11EdgeS005G014082P04AtanP5 = N3.frac (43985066101635163792810069175368916257010865223260536139631056385225686474394407962628118686611785563601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7324fcdf7412941c
  have hBridge3 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23138250839 : Int) * (23138250839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (535378651888484203921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P04AtanDown ^ 2) = (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanDown) := pow_two q11EdgeS005G014082P04AtanDown
  have hBridge10 : (q11EdgeS005G014082P04AtanDown ^ 2) = N3.frac (535378651888484203921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43985066101635163792810069175368916257010865223260536139631056385225686474394407962628118686611785563601 : Int) * (535378651888484203921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (23548665392719299325282579713160990107841038817670853282908483989222813986285732130098553306355857065986154459503394799079521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P04AtanP5 * (q11EdgeS005G014082P04AtanDown ^ 2)) = N3.frac (23548665392719299325282579713160990107841038817670853282908483989222813986285732130098553306355857065986154459503394799079521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23548665392719299325282579713160990107841038817670853282908483989222813986285732130098553306355857065986154459503394799079521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (23548665392719299325282579713160990107841038817670853282908483989222813986285732130098553306355857065986154459503394799079521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P04AtanP5 * (q11EdgeS005G014082P04AtanDown ^ 2)) = q11EdgeS005G014082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P04AtanDown ^ 2) 5 q11EdgeS005G014082P04AtanP5 q11EdgeS005G014082P04AtanP6 q11EdgeS005G014082P04AtanP5_exact hBridge19
def q11EdgeS005G014082P04AtanSeries : QI := ⟨((295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Rat) / (4095 * 2 ^ 520)), ((295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G014082P04AtanShifted : QI := ⟨((295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Rat) / (4095 * 2 ^ 520)), ((295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G014082P04AtanPositive : QI := ⟨((295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Rat) / (4095 * 2 ^ 520)), ((295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G014082P04AtanValue : QI := ⟨((-23134836119 : Rat) / 1099511627776), ((-23134836117 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5a5f5362e21a47ab : q11EdgeS005G014082P04AtanSeries.lo = N3.frac (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f95a7c9c9610060 : q11EdgeS005G014082P04AtanSeries.hi = N3.frac (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanSeries_exact : atser q11EdgeS005G014082P04AtanRatio = q11EdgeS005G014082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082P04AtanRatio q11EdgeS005G014082P04AtanDown q11EdgeS005G014082P04AtanUp q11EdgeS005G014082P04AtanH0 q11EdgeS005G014082P04AtanP6 q11EdgeS005G014082P04AtanSeries
    q11EdgeS005G014082P04AtanDown_exact q11EdgeS005G014082P04AtanUp_exact q11EdgeS005G014082P04AtanH0_exact q11EdgeS005G014082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P04AtanDown = N3.frac (23138250839) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P04AtanUp = N3.frac (2892281355) (137438953472) := by simp only [q11EdgeS005G014082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P04AtanH0 = N3.frac (813288669497224360627889209403669502110094930754796032545664799018076417675779533513652383777496100467283988635104984816543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b30379d565bbfd1d
  have hBridge7 : q11EdgeS005G014082P04AtanP6 = N3.frac (23548665392719299325282579713160990107841038817670853282908483989222813986285732130098553306355857065986154459503394799079521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aee14001dcbcfab4
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23138250839 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G014082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (23138250839 : Int) * (813288669497224360627889209403669502110094930754796032545664799018076417675779533513652383777496100467283988635104984816543 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (18818077239343345270469496066283502546877616301906806203323599841692773047452720221301295886893999135956362042087484379784458330829577 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanH0) = N3.frac (18818077239343345270469496066283502546877616301906806203323599841692773047452720221301295886893999135956362042087484379784458330829577) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23138250839 : Int) * (23548665392719299325282579713160990107841038817670853282908483989222813986285732130098553306355857065986154459503394799079521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (544874926780417592104711783960131658704823616901604188999103134023852842676116775952982108193474633789618216784988016233149963205968119 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanP6) = N3.frac (544874926780417592104711783960131658704823616901604188999103134023852842676116775952982108193474633789618216784988016233149963205968119) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (544874926780417592104711783960131658704823616901604188999103134023852842676116775952982108193474633789618216784988016233149963205968119 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (544874926780417592104711783960131658704823616901604188999103134023852842676116775952982108193474633789618216784988016233149963205968119 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanP6) / (13 : Rat)) = N3.frac (544874926780417592104711783960131658704823616901604188999103134023852842676116775952982108193474633789618216784988016233149963205968119) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((18818077239343345270469496066283502546877616301906806203323599841692773047452720221301295886893999135956362042087484379784458330829577 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (544874926780417592104711783960131658704823616901604188999103134023852842676116775952982108193474633789618216784988016233149963205968119 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanH0) - ((q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanP6) / (13 : Rat))) = N3.frac (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((18818077239343345270469496066283502546877616301906806203323599841692773047452720221301295886893999135956362042087484379784458330829577 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (544874926780417592104711783960131658704823616901604188999103134023852842676116775952982108193474633789618216784988016233149963205968119 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (295745572851879175824369868747001621315013779125238477492405356815179796392559772954829739663146850379658535157232343380373910901924961225865088041056849735661 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanH0) + ((q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanP6) / (13 : Rat))) = N3.frac (295745572851879175824369868747001621315013779125238477492405356815179796392559772954829739663146850379658535157232343380373910901924961225865088041056849735661) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2892281355 : Int) * 1099511627776 - (23138250839 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G014082P04AtanUp - q11EdgeS005G014082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((295745572851879175824369868747001621315013779125238477492405356815179796392559772954829739663146850379658535157232343380373910901924961225865088041056849735661 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanH0) + ((q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P04AtanUp - q11EdgeS005G014082P04AtanDown)) = N3.frac (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G014082P04AtanSeries.lo = N3.frac (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a5f5362e21a47ab
  have hBridge52 : q11EdgeS005G014082P04AtanSeries.hi = N3.frac (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f95a7c9c9610060
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanH0) - ((q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanP6) / (13 : Rat))) = q11EdgeS005G014082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanH0) + ((q11EdgeS005G014082P04AtanDown * q11EdgeS005G014082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P04AtanUp - q11EdgeS005G014082P04AtanDown)) = q11EdgeS005G014082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2269034334d0f943 : q11EdgeS005G014082P04AtanShifted.lo = N3.frac (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4624c8e06acc8f2 : q11EdgeS005G014082P04AtanShifted.hi = N3.frac (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanShifted_exact : atanS q11EdgeS005G014082P04AtanReduced = q11EdgeS005G014082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082P04AtanReduced q11EdgeS005G014082P04AtanRatio q11EdgeS005G014082P04AtanIndex q11EdgeS005G014082P04AtanSeries q11EdgeS005G014082P04AtanShifted
    q11EdgeS005G014082P04AtanIndex_exact q11EdgeS005G014082P04AtanRatio_exact q11EdgeS005G014082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P04AtanSeries.lo = N3.frac (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a5f5362e21a47ab
  have hBridge5 : q11EdgeS005G014082P04AtanSeries.hi = N3.frac (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f95a7c9c9610060
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G014082P04AtanSeries.lo) = N3.frac (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G014082P04AtanSeries.hi) = N3.frac (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G014082P04AtanShifted.lo = N3.frac (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2269034334d0f943
  have hBridge17 : q11EdgeS005G014082P04AtanShifted.hi = N3.frac (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4624c8e06acc8f2
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G014082P04AtanSeries.lo) = q11EdgeS005G014082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G014082P04AtanSeries.hi) = q11EdgeS005G014082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G014082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c0cd0e547bfb801a : q11EdgeS005G014082P04AtanPositive.lo = N3.frac (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d48efa29f75fe4e : q11EdgeS005G014082P04AtanPositive.hi = N3.frac (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P04AtanPositive_exact : atanP q11EdgeS005G014082P04AtanMagnitude = q11EdgeS005G014082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082P04AtanMagnitude q11EdgeS005G014082P04AtanReduced q11EdgeS005G014082P04AtanShifted q11EdgeS005G014082P04AtanPositive
    q11EdgeS005G014082P04AtanReduced_exact q11EdgeS005G014082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P04AtanMagnitude = N3.frac (5208810000077444501) (247518587368750000000) := by simp only [q11EdgeS005G014082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (5208810000077444501 : Int) * 1 ≤ (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P04AtanShifted.lo = N3.frac (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2269034334d0f943
  have hBridge10 : q11EdgeS005G014082P04AtanShifted.hi = N3.frac (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4624c8e06acc8f2
  have hBridge11 : q11EdgeS005G014082P04AtanPositive.lo = N3.frac (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0cd0e547bfb801a
  have hBridge12 : q11EdgeS005G014082P04AtanPositive.hi = N3.frac (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d48efa29f75fe4e
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt15 : (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G014082P04AtanShifted.lo = q11EdgeS005G014082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G014082P04AtanShifted.hi = q11EdgeS005G014082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G014082P04AtanValue_exact : atanI q11EdgeS005G014082P04AtanArgument = q11EdgeS005G014082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082P04AtanArgument q11EdgeS005G014082P04AtanMagnitude q11EdgeS005G014082P04AtanPositive q11EdgeS005G014082P04AtanValue
    q11EdgeS005G014082P04AtanMagnitude_exact q11EdgeS005G014082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P04AtanArgument = N3.frac (-5208810000077444501) (247518587368750000000) := by simp only [q11EdgeS005G014082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-5208810000077444501 : Int) * 1 < (0 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P04AtanPositive.lo = N3.frac (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0cd0e547bfb801a
  have hBridge10 : q11EdgeS005G014082P04AtanPositive.hi = N3.frac (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d48efa29f75fe4e
  have hBridge11 : (-q11EdgeS005G014082P04AtanPositive.hi) = N3.frac (-295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381) (((4095 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4095 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (-23134836119 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) ≤ (-295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7179466427917143375596192536579013057741664217120347902991267344620981307012086755332263830165820800056825208976868514952428802114592104206373929204138087809024 rfl
  have hInt14 : (-295745572864662736137913856934509261971016795147278986886618413677948044142225670225296679877539503871703534779131834663316071022681820686271773569386108006381 : Int) * 1099511627776 < ((-23134836119 : Int)+1) * ((4095 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6876206781200280015829249349540139554617504559923069922743896588061418360994614011388677034088507401259188988597188541878578468314827723999871393721919991709695 rfl
  have hBridge15 : (rdn (-q11EdgeS005G014082P04AtanPositive.hi)) = N3.frac (-23134836119) 1099511627776 := root129_rdn_cert (-23134836119 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G014082P04AtanPositive.lo) = N3.frac (-295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691) (((4095 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4095 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt18 : ((-23134836117 : Int)-1) * ((4095 * 2 ^ 520 : Nat) : Int) < (-295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7179466428294574055733751966397142235177104137876729144792411252528381777641728557885262087826457204452188417020683343704540912165965315831574293074318138015743 rfl
  have hInt19 : (-295745572851879175824026597543129958231987810701343594547421317936531785753490337980394712372260896810808156429070454361086451425350418775638203564237089820691 : Int) * 1099511627776 ≤ (-23134836117 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6876206780822849335691689919722010377182064639166688680942752680154017890364972208835678776427870996863825780553373713126466358263454512374671029851739941502976 rfl
  have hBridge20 : (rup (-q11EdgeS005G014082P04AtanPositive.lo)) = N3.frac (-23134836117) 1099511627776 := root129_rup_cert (-23134836117 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G014082P04AtanValue.lo = N3.frac (-23134836119) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G014082P04AtanValue.hi = N3.frac (-23134836117) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-23134836119 : Int) * 1099511627776 = (-23134836119 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G014082P04AtanPositive.hi)) = q11EdgeS005G014082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-23134836117 : Int) * 1099511627776 = (-23134836117 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G014082P04AtanPositive.lo)) = q11EdgeS005G014082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G014082P04 : EV := ⟨⟨((-2105275621 : Rat) / 1099511627776), ((-1052637809 : Rat) / 549755813888)⟩, ⟨((46089298487 : Rat) / 549755813888), ((92178596975 : Rat) / 1099511627776)⟩, ⟨((-23134836119 : Rat) / 1099511627776), ((-23134836117 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G014082P04AtU_exact : edge q11EdgeS005G014082P04U q11EdgeS005G014082Y = q11EdgeS005G014082P04 := by
  refine q11Edge082_exact q11EdgeS005G014082P04U q11EdgeS005G014082Y q11EdgeS005G014082P04LogArgument q11EdgeS005G014082P04AtanArgument q11EdgeS005G014082P04LogValue q11EdgeS005G014082P04AtanValue q11EdgeS005G014082P04
    q11EdgeS005G014082P04LogArgument_exact q11EdgeS005G014082P04AtanArgument_exact q11EdgeS005G014082P04LogValue_exact q11EdgeS005G014082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P04U = N3.frac (-5208810000077444501) (227664057987200005000) := by simp only [q11EdgeS005G014082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-5208810000077444501 : Int) * 1 < (0 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G014082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082P04LogValue.lo = N3.frac (46089298487) (274877906944) := by simp only [q11EdgeS005G014082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082P04LogValue.hi = N3.frac (92178596975) (549755813888) := by simp only [q11EdgeS005G014082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (46089298487 : Int) * (549755813888 : Int) = (46089298487 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.lo) = N3.frac (46089298487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (92178596975 : Int) * (1099511627776 : Int) = (92178596975 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.hi) = N3.frac (92178596975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082P04AtanValue.lo = N3.frac (-23134836119) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082P04AtanValue.hi = N3.frac (-23134836117) (1099511627776) := by simp only [q11EdgeS005G014082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((92178596975 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1007333030801 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1007333030801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-5208810000077444501 : Int) * (-1007333030801 : Int) * (250319278983595931670025338880000 : Int) = (5247006364244569213911201075301 : Int) * 227664057987200005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.hi) - (1 : Rat))) = N3.frac (5247006364244569213911201075301) (250319278983595931670025338880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (-23134836119 : Int) * (3128990987294949145875316736 : Int) = (-71578774439780183398515625 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082P04AtanValue.lo) = N3.frac (-71578774439780183398515625) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (14724663469623290098236784640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5247006364244569213911201075301 : Int) * 3128990987294949145875316736 + (-71578774439780183398515625 : Int) * 250319278983595931670025338880000) * (14724663469623290098236784640000 : Int) = (-28193858290461497527649936747 : Int) * 250319278983595931670025338880000 * 3128990987294949145875316736 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P04AtanValue.lo)) = N3.frac (-28193858290461497527649936747) (14724663469623290098236784640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((46089298487 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-503666515401 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.lo) - (1 : Rat)) = N3.frac (-503666515401) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-5208810000077444501 : Int) * (-503666515401 : Int) * (125159639491797965835012669440000 : Int) = (2623503182124889011955639259901 : Int) * 227664057987200005000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.lo) - (1 : Rat))) = N3.frac (2623503182124889011955639259901) (125159639491797965835012669440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (-23134836117 : Int) * (3128990987294949145875316736 : Int) = (-71578774433592218714296875 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082P04AtanValue.hi) = N3.frac (-71578774433592218714296875) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2623503182124889011955639259901 : Int) * 3128990987294949145875316736 + (-71578774433592218714296875 : Int) * 125159639491797965835012669440000) * (125159639491797965835012669440000 : Int) = (-239647795218799736616235740099 : Int) * 125159639491797965835012669440000 * 3128990987294949145875316736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P04AtanValue.hi)) = N3.frac (-239647795218799736616235740099) (125159639491797965835012669440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14724663469623290098236784640000 : Nat) := by decide +kernel
  have hInt79 : (-2105275621 : Int) * 14724663469623290098236784640000 ≤ (-28193858290461497527649936747 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-28193858290461497527649936747 : Int) * 1099511627776 < ((-2105275621 : Int)+1) * 14724663469623290098236784640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P04AtanValue.lo))) = N3.frac (-2105275621) 1099511627776 := root129_rdn_cert (-2105275621 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (125159639491797965835012669440000 : Nat) := by decide +kernel
  have hInt83 : ((-2105275618 : Int)-1) * 125159639491797965835012669440000 < (-239647795218799736616235740099 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-239647795218799736616235740099 : Int) * 1099511627776 ≤ (-2105275618 : Int) * 125159639491797965835012669440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P04AtanValue.hi))) = N3.frac (-2105275618) 1099511627776 := root129_rup_cert (-2105275618 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082P04.g.lo = N3.frac (-2105275621) (1099511627776) := by simp only [q11EdgeS005G014082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-2105275621 : Int) * 1099511627776 = (-2105275621 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P04AtanValue.lo))) = q11EdgeS005G014082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082P04.g.hi = N3.frac (-1052637809) (549755813888) := by simp only [q11EdgeS005G014082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-2105275618 : Int) * 549755813888 = (-1052637809 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P04AtanValue.hi))) = q11EdgeS005G014082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082P04.l.lo = N3.frac (46089298487) (549755813888) := by simp only [q11EdgeS005G014082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (46089298487 : Int) * 549755813888 = (46089298487 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.lo) = q11EdgeS005G014082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082P04.l.hi = N3.frac (92178596975) (1099511627776) := by simp only [q11EdgeS005G014082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (92178596975 : Int) * 1099511627776 = (92178596975 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P04LogValue.hi) = q11EdgeS005G014082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082P04.a.lo = N3.frac (-23134836119) (1099511627776) := by simp only [q11EdgeS005G014082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-23134836119 : Int) * 1099511627776 = (-23134836119 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082P04AtanValue.lo = q11EdgeS005G014082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082P04.a.hi = N3.frac (-23134836117) (1099511627776) := by simp only [q11EdgeS005G014082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-23134836117 : Int) * 1099511627776 = (-23134836117 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082P04AtanValue.hi = q11EdgeS005G014082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082P04_exact : edge (q11EdgeS005G014082X - pinnedEdge 4) q11EdgeS005G014082Y = q11EdgeS005G014082P04 := by
  rw [q11EdgeS005G014082P04U_exact]
  exact q11EdgeS005G014082P04AtU_exact

end Li2Lean.P0.Q11Data
end
