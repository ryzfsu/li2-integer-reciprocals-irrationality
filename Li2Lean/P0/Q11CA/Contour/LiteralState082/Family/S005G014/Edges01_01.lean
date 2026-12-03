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

def q11EdgeS005G014082P01U : Rat := ((40082605872561278687 : Rat) / 113832028993600002500)
def q11EdgeS005G014082P01LogArgument : Rat := ((16922978066790465667294204958892480443969 : Rat) / 12957730824799791598001104968000006250000)
def q11EdgeS005G014082P01AtanArgument : Rat := ((40082605872561278687 : Rat) / 123759293684375000000)
theorem q11EdgeS005G014082P01U_exact : q11EdgeS005G014082X - pinnedEdge 1 = q11EdgeS005G014082P01U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 32 - (12 : Int) * 227664057987200005000) * (113832028993600002500 : Int) = (40082605872561278687 : Int) * 227664057987200005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X - pinnedEdge 1) = N3.frac (40082605872561278687) (113832028993600002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082P01U = N3.frac (40082605872561278687) (113832028993600002500) := by simp only [q11EdgeS005G014082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40082605872561278687 : Int) * 113832028993600002500 = (40082605872561278687 : Int) * 113832028993600002500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X - pinnedEdge 1) = q11EdgeS005G014082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082P01LogArgument_exact : q11EdgeS005G014082P01U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082P01LogArgument := by
  have hBridge1 : q11EdgeS005G014082P01U = N3.frac (40082605872561278687) (113832028993600002500) := by simp only [q11EdgeS005G014082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40082605872561278687 : Int) * (40082605872561278687 : Int) * (12957730824799791598001104968000006250000 : Int) = (1606615293535083905175064333892480443969 : Int) * 113832028993600002500 * 113832028993600002500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P01U * q11EdgeS005G014082P01U) = N3.frac (1606615293535083905175064333892480443969) (12957730824799791598001104968000006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01U ^ 2) = (q11EdgeS005G014082P01U * q11EdgeS005G014082P01U) := pow_two q11EdgeS005G014082P01U
  have hBridge8 : (q11EdgeS005G014082P01U ^ 2) = N3.frac (1606615293535083905175064333892480443969) (12957730824799791598001104968000006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2073236931967966655680176794880001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49503717473750000 : Int) * (49503717473750000 : Int) * (2073236931967966655680176794880001 : Int) = (2450618043720861081939062500000000 : Int) * 45532811597440001 * 45532811597440001 := by decide +kernel
  have hBridge14 : (q11EdgeS005G014082Y * q11EdgeS005G014082Y) = N3.frac (2450618043720861081939062500000000) (2073236931967966655680176794880001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G014082Y ^ 2) = (q11EdgeS005G014082Y * q11EdgeS005G014082Y) := pow_two q11EdgeS005G014082Y
  have hBridge16 : (q11EdgeS005G014082Y ^ 2) = N3.frac (2450618043720861081939062500000000) (2073236931967966655680176794880001) := hBridge15.trans hBridge14
  have hInt17 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2073236931967966655680176794880001 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1606615293535083905175064333892480443969 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 12957730824799791598001104968000006250000) * (12957730824799791598001104968000006250000 : Int) = (16922978066790465667294204958892480443969 : Int) * 12957730824799791598001104968000006250000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082P01U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (16922978066790465667294204958892480443969) (12957730824799791598001104968000006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082P01LogArgument = N3.frac (16922978066790465667294204958892480443969) (12957730824799791598001104968000006250000) := by simp only [q11EdgeS005G014082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16922978066790465667294204958892480443969 : Int) * 12957730824799791598001104968000006250000 = (16922978066790465667294204958892480443969 : Int) * 12957730824799791598001104968000006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082P01U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082P01AtanArgument_exact : q11EdgeS005G014082P01U / q11EdgeS005G014082Y = q11EdgeS005G014082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G014082P01U = N3.frac (40082605872561278687) (113832028993600002500) := by simp only [q11EdgeS005G014082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (40082605872561278687 : Int) * 45532811597440001 * (123759293684375000000 : Int) = (40082605872561278687 : Int) * 113832028993600002500 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P01U / q11EdgeS005G014082Y) = N3.frac (40082605872561278687) (123759293684375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082P01AtanArgument = N3.frac (40082605872561278687) (123759293684375000000) := by simp only [q11EdgeS005G014082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (40082605872561278687 : Int) * 123759293684375000000 = (40082605872561278687 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P01U / q11EdgeS005G014082Y) = q11EdgeS005G014082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082P01LogK : Int := 0
def q11EdgeS005G014082P01LogDown : Rat := ((1435977596125 : Rat) / 1099511627776)
def q11EdgeS005G014082P01LogUp : Rat := ((717988798063 : Rat) / 549755813888)
def q11EdgeS005G014082P01LogY : Rat := ((336465968349 : Rat) / 2535489223901)
theorem q11EdgeS005G014082P01LogK_exact : logRed q11EdgeS005G014082P01LogArgument = q11EdgeS005G014082P01LogK := by
  have hBridge1 : q11EdgeS005G014082P01LogArgument = N3.frac (16922978066790465667294204958892480443969) (12957730824799791598001104968000006250000) := by simp only [q11EdgeS005G014082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (12957730824799791598001104968000006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-6020156284202405186623346649265338337871 : Int) * 16922978066790465667294204958892480443969 + (7862408482912918695415602570011633297057 : Int) * 12957730824799791598001104968000006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082P01LogArgument.num = (16922978066790465667294204958892480443969 : Int) ∧ q11EdgeS005G014082P01LogArgument.den = (12957730824799791598001104968000006250000 : Nat) := N3.canonical hInt2 (-6020156284202405186623346649265338337871) (7862408482912918695415602570011633297057) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16922978066790465667294204958892480443969 := by decide +kernel
  have hInt6 : (16922978066790465667294204958892480443969 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 16922978066790465667294204958892480443969 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 12957730824799791598001104968000006250000 := by decide +kernel
  have hInt9 : (12957730824799791598001104968000006250000 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 12957730824799791598001104968000006250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16922978066790465667294204958892480443969 : Int) * 1 * (12957730824799791598001104968000006250000 : Int) = (16922978066790465667294204958892480443969 : Int) * 12957730824799791598001104968000006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P01LogArgument / pow2z (0 : Int)) = N3.frac (16922978066790465667294204958892480443969) (12957730824799791598001104968000006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12957730824799791598001104968000006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (16922978066790465667294204958892480443969 : Int) * 3 ≤ (4 : Int) * 12957730824799791598001104968000006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G014082P01LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (12957730824799791598001104968000006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 12957730824799791598001104968000006250000 ≤ (16922978066790465667294204958892480443969 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G014082P01LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 133 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082P01LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16922978066790465667294204958892480443969 : Int) - (Nat.log2 12957730824799791598001104968000006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G014082P01LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G014082P01LogDown_exact : rdn (q11EdgeS005G014082P01LogArgument / pow2z q11EdgeS005G014082P01LogK) = q11EdgeS005G014082P01LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G014082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P01LogArgument = N3.frac (16922978066790465667294204958892480443969) (12957730824799791598001104968000006250000) := by simp only [q11EdgeS005G014082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16922978066790465667294204958892480443969 : Int) * 1 * (12957730824799791598001104968000006250000 : Int) = (16922978066790465667294204958892480443969 : Int) * 12957730824799791598001104968000006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P01LogArgument / pow2z q11EdgeS005G014082P01LogK) = N3.frac (16922978066790465667294204958892480443969) (12957730824799791598001104968000006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12957730824799791598001104968000006250000 : Nat) := by decide +kernel
  have hInt17 : (1435977596125 : Int) * 12957730824799791598001104968000006250000 ≤ (16922978066790465667294204958892480443969 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (16922978066790465667294204958892480443969 : Int) * 1099511627776 < ((1435977596125 : Int)+1) * 12957730824799791598001104968000006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082P01LogArgument / pow2z q11EdgeS005G014082P01LogK)) = N3.frac (1435977596125) 1099511627776 := root129_rdn_cert (1435977596125 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P01LogDown = N3.frac (1435977596125) (1099511627776) := by simp only [q11EdgeS005G014082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1435977596125 : Int) * 1099511627776 = (1435977596125 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082P01LogArgument / pow2z q11EdgeS005G014082P01LogK)) = q11EdgeS005G014082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P01LogUp_exact : rup (q11EdgeS005G014082P01LogArgument / pow2z q11EdgeS005G014082P01LogK) = q11EdgeS005G014082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G014082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P01LogArgument = N3.frac (16922978066790465667294204958892480443969) (12957730824799791598001104968000006250000) := by simp only [q11EdgeS005G014082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16922978066790465667294204958892480443969 : Int) * 1 * (12957730824799791598001104968000006250000 : Int) = (16922978066790465667294204958892480443969 : Int) * 12957730824799791598001104968000006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P01LogArgument / pow2z q11EdgeS005G014082P01LogK) = N3.frac (16922978066790465667294204958892480443969) (12957730824799791598001104968000006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12957730824799791598001104968000006250000 : Nat) := by decide +kernel
  have hInt17 : ((1435977596126 : Int)-1) * 12957730824799791598001104968000006250000 < (16922978066790465667294204958892480443969 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (16922978066790465667294204958892480443969 : Int) * 1099511627776 ≤ (1435977596126 : Int) * 12957730824799791598001104968000006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082P01LogArgument / pow2z q11EdgeS005G014082P01LogK)) = N3.frac (1435977596126) 1099511627776 := root129_rup_cert (1435977596126 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P01LogUp = N3.frac (717988798063) (549755813888) := by simp only [q11EdgeS005G014082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1435977596126 : Int) * 549755813888 = (717988798063 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082P01LogArgument / pow2z q11EdgeS005G014082P01LogK)) = q11EdgeS005G014082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P01LogY_exact : logCoordinate q11EdgeS005G014082P01LogDown = q11EdgeS005G014082P01LogY := by
  have hBridge1 : q11EdgeS005G014082P01LogDown = N3.frac (1435977596125) (1099511627776) := by simp only [q11EdgeS005G014082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1435977596125 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (336465968349 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082P01LogDown - (1 : Rat)) = N3.frac (336465968349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1435977596125 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2535489223901 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P01LogDown + (1 : Rat)) = N3.frac (2535489223901) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (336465968349 : Int) * 1099511627776 * (2535489223901 : Int) = (336465968349 : Int) * 1099511627776 * (2535489223901 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082P01LogDown - (1 : Rat)) / (q11EdgeS005G014082P01LogDown + (1 : Rat))) = N3.frac (336465968349) (2535489223901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082P01LogDown = ((q11EdgeS005G014082P01LogDown - (1 : Rat)) / (q11EdgeS005G014082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082P01LogDown = N3.frac (336465968349) (2535489223901) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (336465968349 : Int) * 2535489223901 = (336465968349 : Int) * 2535489223901 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082P01LogDown = q11EdgeS005G014082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082P01LogH0 : Rat := ((607504293737462024607857661721138201757948455698155358845332706269829429310466929255537687408586882564666207950381150161518516 : Rat) / 603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055)
def q11EdgeS005G014082P01LogH1 : Rat := ((94946601534274273611764620083906566781974233161456323844815090959545207813864921412105544755429028983 : Rat) / 281824079344703780279654997461294000102577104657354408193550188228680340034193295563236765982525748165)
def q11EdgeS005G014082P01LogH2 : Rat := ((2959831414792842455721800739384126609713381349707255763360137613023174070176 : Rat) / 14612795414919283958927775794953935097666825029945277048817342039078092137055)
def q11EdgeS005G014082P01LogH3 : Rat := ((460927171831062598433342952746540583604652276708071 : Rat) / 3182275692716302432825564525838072594373066451981277)
def q11EdgeS005G014082P01LogH4 : Rat := ((71734645780412320834308020 : Rat) / 636441854847291435656122299)
def q11EdgeS005G014082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P01LogP1 : Rat := ((113209347857030269785801 : Rat) / 6428705604518095309657801)
def q11EdgeS005G014082P01LogP2 : Rat := ((12816356442214084137869605493016846438421211601 : Rat) / 41328255749562369257474863971923020706143720155601)
def q11EdgeS005G014082P01LogP3 : Rat := ((1450931354726305118793001201927340857519120466967988408868777166277401 : Rat) / 265687189362168799253232287180980638139396818726277764523951673437783493401)
def q11EdgeS005G014082P01LogP4 : Rat := ((164258992453882456603076101050937463983931059129789897299966374188377328260419673688816983201 : Rat) / 1708024723301235031997909075522993940015618816105178231476061746840486909298141185231737975651671201)
def q11EdgeS005G014082P01LogP5 : Rat := ((18595653415356889144284815997451069427766774439355859940022008135544438771797312320393919789480261155867585285329001 : Rat) / 10980388111342118628248010625093987668156695000368825182201407908952933570569186676399170522643004294723019943370141076689001)
def q11EdgeS005G014082P01LogP6 : Rat := ((2105201796127911055382439284857043747748286244205450578865386658997332997891728581113286164878752916665788701715731125380206865328083314801 : Rat) / 70589682591168941565359410242839027718209359831163131054450495805652879121859142164907146812508383425076415513475329541027787478131206840383410546801)
theorem q11EdgeS005G014082P01LogH6_exact : hsum (q11EdgeS005G014082P01LogY ^ 2) 6 0 = q11EdgeS005G014082P01LogH6 := by
  have hBridge1 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge8 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082P01LogH5_exact : hsum (q11EdgeS005G014082P01LogY ^ 2) 5 1 = q11EdgeS005G014082P01LogH5 := by
  have hBridge1 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge8 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113209347857030269785801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6428705604518095309657801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH6)) = q11EdgeS005G014082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P01LogY ^ 2) 5 0 q11EdgeS005G014082P01LogH6 q11EdgeS005G014082P01LogH5 q11EdgeS005G014082P01LogH6_exact hBridge32
theorem q11EdgeS005G014082P01LogH4_exact : hsum (q11EdgeS005G014082P01LogY ^ 2) 4 2 = q11EdgeS005G014082P01LogH4 := by
  have hBridge1 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge8 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P01LogH4 = N3.frac (71734645780412320834308020) (636441854847291435656122299) := by simp only [q11EdgeS005G014082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70715761649699048406235811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113209347857030269785801 : Int) * (1 : Int) * (70715761649699048406235811 : Int) = (113209347857030269785801 : Int) * 6428705604518095309657801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH5) = N3.frac (113209347857030269785801) (70715761649699048406235811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70715761649699048406235811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (636441854847291435656122299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70715761649699048406235811 + (113209347857030269785801 : Int) * 9) * (636441854847291435656122299 : Int) = (71734645780412320834308020 : Int) * 9 * 70715761649699048406235811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH5)) = N3.frac (71734645780412320834308020) (636441854847291435656122299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (636441854847291435656122299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (636441854847291435656122299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71734645780412320834308020 : Int) * 636441854847291435656122299 = (71734645780412320834308020 : Int) * 636441854847291435656122299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH5)) = q11EdgeS005G014082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P01LogY ^ 2) 4 1 q11EdgeS005G014082P01LogH5 q11EdgeS005G014082P01LogH4 q11EdgeS005G014082P01LogH5_exact hBridge32
theorem q11EdgeS005G014082P01LogH3_exact : hsum (q11EdgeS005G014082P01LogY ^ 2) 3 3 = q11EdgeS005G014082P01LogH3 := by
  have hBridge1 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge8 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P01LogH3 = N3.frac (460927171831062598433342952746540583604652276708071) (3182275692716302432825564525838072594373066451981277) := by simp only [q11EdgeS005G014082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P01LogH4 = N3.frac (71734645780412320834308020) (636441854847291435656122299) := by simp only [q11EdgeS005G014082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (636441854847291435656122299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (454610813245186061832223503691153227767580921711611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113209347857030269785801 : Int) * (71734645780412320834308020 : Int) * (454610813245186061832223503691153227767580921711611 : Int) = (902336940839505228731349865055336548153050713780 : Int) * 6428705604518095309657801 * 636441854847291435656122299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH4) = N3.frac (902336940839505228731349865055336548153050713780) (454610813245186061832223503691153227767580921711611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (454610813245186061832223503691153227767580921711611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3182275692716302432825564525838072594373066451981277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 454610813245186061832223503691153227767580921711611 + (902336940839505228731349865055336548153050713780 : Int) * 7) * (3182275692716302432825564525838072594373066451981277 : Int) = (460927171831062598433342952746540583604652276708071 : Int) * 7 * 454610813245186061832223503691153227767580921711611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH4)) = N3.frac (460927171831062598433342952746540583604652276708071) (3182275692716302432825564525838072594373066451981277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3182275692716302432825564525838072594373066451981277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3182275692716302432825564525838072594373066451981277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (460927171831062598433342952746540583604652276708071 : Int) * 3182275692716302432825564525838072594373066451981277 = (460927171831062598433342952746540583604652276708071 : Int) * 3182275692716302432825564525838072594373066451981277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH4)) = q11EdgeS005G014082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P01LogY ^ 2) 3 2 q11EdgeS005G014082P01LogH4 q11EdgeS005G014082P01LogH3 q11EdgeS005G014082P01LogH4_exact hBridge32
theorem q11EdgeS005G014082P01LogH2_exact : hsum (q11EdgeS005G014082P01LogY ^ 2) 2 4 = q11EdgeS005G014082P01LogH2 := by
  have hBridge1 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge8 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P01LogH2 = N3.frac (2959831414792842455721800739384126609713381349707255763360137613023174070176) (14612795414919283958927775794953935097666825029945277048817342039078092137055) := by simp only [q11EdgeS005G014082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P01LogH3 = N3.frac (460927171831062598433342952746540583604652276708071) (3182275692716302432825564525838072594373066451981277) := by simp only [q11EdgeS005G014082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3182275692716302432825564525838072594373066451981277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2922559082983856791785555158990787019533365005989055409763468407815618427411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113209347857030269785801 : Int) * (460927171831062598433342952746540583604652276708071 : Int) * (2922559082983856791785555158990787019533365005989055409763468407815618427411 : Int) = (7454466361797132787249116078667918036003268743640070719333841041511128553 : Int) * 6428705604518095309657801 * 3182275692716302432825564525838072594373066451981277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH3) = N3.frac (7454466361797132787249116078667918036003268743640070719333841041511128553) (2922559082983856791785555158990787019533365005989055409763468407815618427411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2922559082983856791785555158990787019533365005989055409763468407815618427411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14612795414919283958927775794953935097666825029945277048817342039078092137055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2922559082983856791785555158990787019533365005989055409763468407815618427411 + (7454466361797132787249116078667918036003268743640070719333841041511128553 : Int) * 5) * (14612795414919283958927775794953935097666825029945277048817342039078092137055 : Int) = (2959831414792842455721800739384126609713381349707255763360137613023174070176 : Int) * 5 * 2922559082983856791785555158990787019533365005989055409763468407815618427411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH3)) = N3.frac (2959831414792842455721800739384126609713381349707255763360137613023174070176) (14612795414919283958927775794953935097666825029945277048817342039078092137055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14612795414919283958927775794953935097666825029945277048817342039078092137055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14612795414919283958927775794953935097666825029945277048817342039078092137055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2959831414792842455721800739384126609713381349707255763360137613023174070176 : Int) * 14612795414919283958927775794953935097666825029945277048817342039078092137055 = (2959831414792842455721800739384126609713381349707255763360137613023174070176 : Int) * 14612795414919283958927775794953935097666825029945277048817342039078092137055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH3)) = q11EdgeS005G014082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P01LogY ^ 2) 2 3 q11EdgeS005G014082P01LogH3 q11EdgeS005G014082P01LogH2 q11EdgeS005G014082P01LogH3_exact hBridge32
theorem q11EdgeS005G014082P01LogH1_exact : hsum (q11EdgeS005G014082P01LogY ^ 2) 1 5 = q11EdgeS005G014082P01LogH1 := by
  have hBridge1 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge8 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P01LogH1 = N3.frac (94946601534274273611764620083906566781974233161456323844815090959545207813864921412105544755429028983) (281824079344703780279654997461294000102577104657354408193550188228680340034193295563236765982525748165) := by simp only [q11EdgeS005G014082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P01LogH2 = N3.frac (2959831414792842455721800739384126609713381349707255763360137613023174070176) (14612795414919283958927775794953935097666825029945277048817342039078092137055) := by simp only [q11EdgeS005G014082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14612795414919283958927775794953935097666825029945277048817342039078092137055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (93941359781567926759884999153764666700859034885784802731183396076226780011397765187745588660841916055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113209347857030269785801 : Int) * (2959831414792842455721800739384126609713381349707255763360137613023174070176 : Int) * (93941359781567926759884999153764666700859034885784802731183396076226780011397765187745588660841916055 : Int) = (335080584235448950626540310047300027038399425223840371210564961106142600822385408119985364862370976 : Int) * 6428705604518095309657801 * 14612795414919283958927775794953935097666825029945277048817342039078092137055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH2) = N3.frac (335080584235448950626540310047300027038399425223840371210564961106142600822385408119985364862370976) (93941359781567926759884999153764666700859034885784802731183396076226780011397765187745588660841916055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93941359781567926759884999153764666700859034885784802731183396076226780011397765187745588660841916055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (281824079344703780279654997461294000102577104657354408193550188228680340034193295563236765982525748165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 93941359781567926759884999153764666700859034885784802731183396076226780011397765187745588660841916055 + (335080584235448950626540310047300027038399425223840371210564961106142600822385408119985364862370976 : Int) * 3) * (281824079344703780279654997461294000102577104657354408193550188228680340034193295563236765982525748165 : Int) = (94946601534274273611764620083906566781974233161456323844815090959545207813864921412105544755429028983 : Int) * 3 * 93941359781567926759884999153764666700859034885784802731183396076226780011397765187745588660841916055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH2)) = N3.frac (94946601534274273611764620083906566781974233161456323844815090959545207813864921412105544755429028983) (281824079344703780279654997461294000102577104657354408193550188228680340034193295563236765982525748165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (281824079344703780279654997461294000102577104657354408193550188228680340034193295563236765982525748165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (281824079344703780279654997461294000102577104657354408193550188228680340034193295563236765982525748165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (94946601534274273611764620083906566781974233161456323844815090959545207813864921412105544755429028983 : Int) * 281824079344703780279654997461294000102577104657354408193550188228680340034193295563236765982525748165 = (94946601534274273611764620083906566781974233161456323844815090959545207813864921412105544755429028983 : Int) * 281824079344703780279654997461294000102577104657354408193550188228680340034193295563236765982525748165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH2)) = q11EdgeS005G014082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P01LogY ^ 2) 1 4 q11EdgeS005G014082P01LogH2 q11EdgeS005G014082P01LogH1 q11EdgeS005G014082P01LogH2_exact hBridge32
theorem q11EdgeS005G014082P01LogH0_exact : hsum (q11EdgeS005G014082P01LogY ^ 2) 0 6 = q11EdgeS005G014082P01LogH0 := by
  have hBridge1 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge8 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P01LogH0 = N3.frac (607504293737462024607857661721138201757948455698155358845332706269829429310466929255537687408586882564666207950381150161518516) (603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055) := by simp only [q11EdgeS005G014082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P01LogH1 = N3.frac (94946601534274273611764620083906566781974233161456323844815090959545207813864921412105544755429028983) (281824079344703780279654997461294000102577104657354408193550188228680340034193295563236765982525748165) := by simp only [q11EdgeS005G014082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (281824079344703780279654997461294000102577104657354408193550188228680340034193295563236765982525748165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113209347857030269785801 : Int) * (94946601534274273611764620083906566781974233161456323844815090959545207813864921412105544755429028983 : Int) * (603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 : Int) = (3582947613645500054217077340968880009330230677869973824255271277418082929161662053583308663221646354900111065023390943623461 : Int) * 6428705604518095309657801 * 281824079344703780279654997461294000102577104657354408193550188228680340034193295563236765982525748165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH1) = N3.frac (3582947613645500054217077340968880009330230677869973824255271277418082929161662053583308663221646354900111065023390943623461) (603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 + (3582947613645500054217077340968880009330230677869973824255271277418082929161662053583308663221646354900111065023390943623461 : Int) * 1) * (603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 : Int) = (607504293737462024607857661721138201757948455698155358845332706269829429310466929255537687408586882564666207950381150161518516 : Int) * 1 * 603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH1)) = N3.frac (607504293737462024607857661721138201757948455698155358845332706269829429310466929255537687408586882564666207950381150161518516) (603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (607504293737462024607857661721138201757948455698155358845332706269829429310466929255537687408586882564666207950381150161518516 : Int) * 603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 = (607504293737462024607857661721138201757948455698155358845332706269829429310466929255537687408586882564666207950381150161518516 : Int) * 603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P01LogY ^ 2) * q11EdgeS005G014082P01LogH1)) = q11EdgeS005G014082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P01LogY ^ 2) 0 5 q11EdgeS005G014082P01LogH1 q11EdgeS005G014082P01LogH0 q11EdgeS005G014082P01LogH1_exact hBridge32
theorem q11EdgeS005G014082P01LogP0_exact : (q11EdgeS005G014082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P01LogP0 := by
  have hBridge1 : q11EdgeS005G014082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082P01LogP1_exact : (q11EdgeS005G014082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P01LogP1 := by
  have hBridge1 : q11EdgeS005G014082P01LogP1 = N3.frac (113209347857030269785801) (6428705604518095309657801) := by simp only [q11EdgeS005G014082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge10 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (113209347857030269785801 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 1 * 6428705604518095309657801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P01LogP0 * (q11EdgeS005G014082P01LogY ^ 2)) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (113209347857030269785801 : Int) * 6428705604518095309657801 = (113209347857030269785801 : Int) * 6428705604518095309657801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P01LogP0 * (q11EdgeS005G014082P01LogY ^ 2)) = q11EdgeS005G014082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P01LogY ^ 2) 0 q11EdgeS005G014082P01LogP0 q11EdgeS005G014082P01LogP1 q11EdgeS005G014082P01LogP0_exact hBridge19
theorem q11EdgeS005G014082P01LogP2_exact : (q11EdgeS005G014082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P01LogP2 := by
  have hBridge1 : q11EdgeS005G014082P01LogP2 = N3.frac (12816356442214084137869605493016846438421211601) (41328255749562369257474863971923020706143720155601) := by simp only [q11EdgeS005G014082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P01LogP1 = N3.frac (113209347857030269785801) (6428705604518095309657801) := by simp only [q11EdgeS005G014082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge10 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge9.trans hBridge8
  have hInt11 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41328255749562369257474863971923020706143720155601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (113209347857030269785801 : Int) * (113209347857030269785801 : Int) * (41328255749562369257474863971923020706143720155601 : Int) = (12816356442214084137869605493016846438421211601 : Int) * 6428705604518095309657801 * 6428705604518095309657801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P01LogP1 * (q11EdgeS005G014082P01LogY ^ 2)) = N3.frac (12816356442214084137869605493016846438421211601) (41328255749562369257474863971923020706143720155601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41328255749562369257474863971923020706143720155601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41328255749562369257474863971923020706143720155601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12816356442214084137869605493016846438421211601 : Int) * 41328255749562369257474863971923020706143720155601 = (12816356442214084137869605493016846438421211601 : Int) * 41328255749562369257474863971923020706143720155601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P01LogP1 * (q11EdgeS005G014082P01LogY ^ 2)) = q11EdgeS005G014082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P01LogY ^ 2) 1 q11EdgeS005G014082P01LogP1 q11EdgeS005G014082P01LogP2 q11EdgeS005G014082P01LogP1_exact hBridge19
theorem q11EdgeS005G014082P01LogP3_exact : (q11EdgeS005G014082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P01LogP3 := by
  have hBridge1 : q11EdgeS005G014082P01LogP3 = N3.frac (1450931354726305118793001201927340857519120466967988408868777166277401) (265687189362168799253232287180980638139396818726277764523951673437783493401) := by simp only [q11EdgeS005G014082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P01LogP2 = N3.frac (12816356442214084137869605493016846438421211601) (41328255749562369257474863971923020706143720155601) := by simp only [q11EdgeS005G014082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge10 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge9.trans hBridge8
  have hInt11 : (41328255749562369257474863971923020706143720155601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (265687189362168799253232287180980638139396818726277764523951673437783493401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12816356442214084137869605493016846438421211601 : Int) * (113209347857030269785801 : Int) * (265687189362168799253232287180980638139396818726277764523951673437783493401 : Int) = (1450931354726305118793001201927340857519120466967988408868777166277401 : Int) * 41328255749562369257474863971923020706143720155601 * 6428705604518095309657801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P01LogP2 * (q11EdgeS005G014082P01LogY ^ 2)) = N3.frac (1450931354726305118793001201927340857519120466967988408868777166277401) (265687189362168799253232287180980638139396818726277764523951673437783493401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (265687189362168799253232287180980638139396818726277764523951673437783493401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (265687189362168799253232287180980638139396818726277764523951673437783493401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1450931354726305118793001201927340857519120466967988408868777166277401 : Int) * 265687189362168799253232287180980638139396818726277764523951673437783493401 = (1450931354726305118793001201927340857519120466967988408868777166277401 : Int) * 265687189362168799253232287180980638139396818726277764523951673437783493401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P01LogP2 * (q11EdgeS005G014082P01LogY ^ 2)) = q11EdgeS005G014082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P01LogY ^ 2) 2 q11EdgeS005G014082P01LogP2 q11EdgeS005G014082P01LogP3 q11EdgeS005G014082P01LogP2_exact hBridge19
theorem q11EdgeS005G014082P01LogP4_exact : (q11EdgeS005G014082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P01LogP4 := by
  have hBridge1 : q11EdgeS005G014082P01LogP4 = N3.frac (164258992453882456603076101050937463983931059129789897299966374188377328260419673688816983201) (1708024723301235031997909075522993940015618816105178231476061746840486909298141185231737975651671201) := by simp only [q11EdgeS005G014082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P01LogP3 = N3.frac (1450931354726305118793001201927340857519120466967988408868777166277401) (265687189362168799253232287180980638139396818726277764523951673437783493401) := by simp only [q11EdgeS005G014082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge10 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge9.trans hBridge8
  have hInt11 : (265687189362168799253232287180980638139396818726277764523951673437783493401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1708024723301235031997909075522993940015618816105178231476061746840486909298141185231737975651671201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1450931354726305118793001201927340857519120466967988408868777166277401 : Int) * (113209347857030269785801 : Int) * (1708024723301235031997909075522993940015618816105178231476061746840486909298141185231737975651671201 : Int) = (164258992453882456603076101050937463983931059129789897299966374188377328260419673688816983201 : Int) * 265687189362168799253232287180980638139396818726277764523951673437783493401 * 6428705604518095309657801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P01LogP3 * (q11EdgeS005G014082P01LogY ^ 2)) = N3.frac (164258992453882456603076101050937463983931059129789897299966374188377328260419673688816983201) (1708024723301235031997909075522993940015618816105178231476061746840486909298141185231737975651671201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1708024723301235031997909075522993940015618816105178231476061746840486909298141185231737975651671201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1708024723301235031997909075522993940015618816105178231476061746840486909298141185231737975651671201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (164258992453882456603076101050937463983931059129789897299966374188377328260419673688816983201 : Int) * 1708024723301235031997909075522993940015618816105178231476061746840486909298141185231737975651671201 = (164258992453882456603076101050937463983931059129789897299966374188377328260419673688816983201 : Int) * 1708024723301235031997909075522993940015618816105178231476061746840486909298141185231737975651671201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P01LogP3 * (q11EdgeS005G014082P01LogY ^ 2)) = q11EdgeS005G014082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P01LogY ^ 2) 3 q11EdgeS005G014082P01LogP3 q11EdgeS005G014082P01LogP4 q11EdgeS005G014082P01LogP3_exact hBridge19
theorem q11EdgeS005G014082P01LogP5_exact : (q11EdgeS005G014082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P01LogP5 := by
  have hBridge1 : q11EdgeS005G014082P01LogP5 = N3.frac (18595653415356889144284815997451069427766774439355859940022008135544438771797312320393919789480261155867585285329001) (10980388111342118628248010625093987668156695000368825182201407908952933570569186676399170522643004294723019943370141076689001) := by simp only [q11EdgeS005G014082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P01LogP4 = N3.frac (164258992453882456603076101050937463983931059129789897299966374188377328260419673688816983201) (1708024723301235031997909075522993940015618816105178231476061746840486909298141185231737975651671201) := by simp only [q11EdgeS005G014082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge10 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge9.trans hBridge8
  have hInt11 : (1708024723301235031997909075522993940015618816105178231476061746840486909298141185231737975651671201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10980388111342118628248010625093987668156695000368825182201407908952933570569186676399170522643004294723019943370141076689001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (164258992453882456603076101050937463983931059129789897299966374188377328260419673688816983201 : Int) * (113209347857030269785801 : Int) * (10980388111342118628248010625093987668156695000368825182201407908952933570569186676399170522643004294723019943370141076689001 : Int) = (18595653415356889144284815997451069427766774439355859940022008135544438771797312320393919789480261155867585285329001 : Int) * 1708024723301235031997909075522993940015618816105178231476061746840486909298141185231737975651671201 * 6428705604518095309657801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P01LogP4 * (q11EdgeS005G014082P01LogY ^ 2)) = N3.frac (18595653415356889144284815997451069427766774439355859940022008135544438771797312320393919789480261155867585285329001) (10980388111342118628248010625093987668156695000368825182201407908952933570569186676399170522643004294723019943370141076689001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10980388111342118628248010625093987668156695000368825182201407908952933570569186676399170522643004294723019943370141076689001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10980388111342118628248010625093987668156695000368825182201407908952933570569186676399170522643004294723019943370141076689001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18595653415356889144284815997451069427766774439355859940022008135544438771797312320393919789480261155867585285329001 : Int) * 10980388111342118628248010625093987668156695000368825182201407908952933570569186676399170522643004294723019943370141076689001 = (18595653415356889144284815997451069427766774439355859940022008135544438771797312320393919789480261155867585285329001 : Int) * 10980388111342118628248010625093987668156695000368825182201407908952933570569186676399170522643004294723019943370141076689001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P01LogP4 * (q11EdgeS005G014082P01LogY ^ 2)) = q11EdgeS005G014082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P01LogY ^ 2) 4 q11EdgeS005G014082P01LogP4 q11EdgeS005G014082P01LogP5 q11EdgeS005G014082P01LogP4_exact hBridge19
theorem q11EdgeS005G014082P01LogP6_exact : (q11EdgeS005G014082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P01LogP6 := by
  have hBridge1 : q11EdgeS005G014082P01LogP6 = N3.frac (2105201796127911055382439284857043747748286244205450578865386658997332997891728581113286164878752916665788701715731125380206865328083314801) (70589682591168941565359410242839027718209359831163131054450495805652879121859142164907146812508383425076415513475329541027787478131206840383410546801) := by simp only [q11EdgeS005G014082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P01LogP5 = N3.frac (18595653415356889144284815997451069427766774439355859940022008135544438771797312320393919789480261155867585285329001) (10980388111342118628248010625093987668156695000368825182201407908952933570569186676399170522643004294723019943370141076689001) := by simp only [q11EdgeS005G014082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge10 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge9.trans hBridge8
  have hInt11 : (10980388111342118628248010625093987668156695000368825182201407908952933570569186676399170522643004294723019943370141076689001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (70589682591168941565359410242839027718209359831163131054450495805652879121859142164907146812508383425076415513475329541027787478131206840383410546801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18595653415356889144284815997451069427766774439355859940022008135544438771797312320393919789480261155867585285329001 : Int) * (113209347857030269785801 : Int) * (70589682591168941565359410242839027718209359831163131054450495805652879121859142164907146812508383425076415513475329541027787478131206840383410546801 : Int) = (2105201796127911055382439284857043747748286244205450578865386658997332997891728581113286164878752916665788701715731125380206865328083314801 : Int) * 10980388111342118628248010625093987668156695000368825182201407908952933570569186676399170522643004294723019943370141076689001 * 6428705604518095309657801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P01LogP5 * (q11EdgeS005G014082P01LogY ^ 2)) = N3.frac (2105201796127911055382439284857043747748286244205450578865386658997332997891728581113286164878752916665788701715731125380206865328083314801) (70589682591168941565359410242839027718209359831163131054450495805652879121859142164907146812508383425076415513475329541027787478131206840383410546801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70589682591168941565359410242839027718209359831163131054450495805652879121859142164907146812508383425076415513475329541027787478131206840383410546801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (70589682591168941565359410242839027718209359831163131054450495805652879121859142164907146812508383425076415513475329541027787478131206840383410546801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2105201796127911055382439284857043747748286244205450578865386658997332997891728581113286164878752916665788701715731125380206865328083314801 : Int) * 70589682591168941565359410242839027718209359831163131054450495805652879121859142164907146812508383425076415513475329541027787478131206840383410546801 = (2105201796127911055382439284857043747748286244205450578865386658997332997891728581113286164878752916665788701715731125380206865328083314801 : Int) * 70589682591168941565359410242839027718209359831163131054450495805652879121859142164907146812508383425076415513475329541027787478131206840383410546801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P01LogP5 * (q11EdgeS005G014082P01LogY ^ 2)) = q11EdgeS005G014082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P01LogY ^ 2) 5 q11EdgeS005G014082P01LogP5 q11EdgeS005G014082P01LogP6 q11EdgeS005G014082P01LogP5_exact hBridge19
def q11EdgeS005G014082P01LogPositive : QI := ⟨((293547353185 : Rat) / 1099511627776), ((293547353205 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G014082P01LogPositive_exact : logPos q11EdgeS005G014082P01LogArgument q11EdgeS005G014082P01LogK = q11EdgeS005G014082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082P01LogArgument q11EdgeS005G014082P01LogK q11EdgeS005G014082P01LogDown q11EdgeS005G014082P01LogUp q11EdgeS005G014082P01LogY q11EdgeS005G014082P01LogH0 q11EdgeS005G014082P01LogP6 q11EdgeS005G014082P01LogPositive
    q11EdgeS005G014082P01LogDown_exact q11EdgeS005G014082P01LogUp_exact q11EdgeS005G014082P01LogY_exact q11EdgeS005G014082P01LogH0_exact q11EdgeS005G014082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P01LogDown = N3.frac (1435977596125) (1099511627776) := by simp only [q11EdgeS005G014082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P01LogUp = N3.frac (717988798063) (549755813888) := by simp only [q11EdgeS005G014082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P01LogY = N3.frac (336465968349) (2535489223901) := by simp only [q11EdgeS005G014082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082P01LogH0 = N3.frac (607504293737462024607857661721138201757948455698155358845332706269829429310466929255537687408586882564666207950381150161518516) (603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055) := by simp only [q11EdgeS005G014082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P01LogP6 = N3.frac (2105201796127911055382439284857043747748286244205450578865386658997332997891728581113286164878752916665788701715731125380206865328083314801) (70589682591168941565359410242839027718209359831163131054450495805652879121859142164907146812508383425076415513475329541027787478131206840383410546801) := by simp only [q11EdgeS005G014082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1435977596125 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2535489223901 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2535489223901 ≤ (336465968349 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G014082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (336465968349 : Int) * (607504293737462024607857661721138201757948455698155358845332706269829429310466929255537687408586882564666207950381150161518516 : Int) * (1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555 : Int) = (204404520468550496487296895145361635056944661254108969666938451534158942616004298713304965664594249859819560269982796232731705242233450084 : Int) * 2535489223901 * 603921346123816524553640584380169321748618225020285385021077434992411346381305267201954378745365236209766096885357759217895055 := by decide +kernel
  have hBridge21 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogH0) = N3.frac (204404520468550496487296895145361635056944661254108969666938451534158942616004298713304965664594249859819560269982796232731705242233450084) (1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (204404520468550496487296895145361635056944661254108969666938451534158942616004298713304965664594249859819560269982796232731705242233450084 : Int) * (1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555 : Int) = (408809040937100992974593790290723270113889322508217939333876903068317885232008597426609931329188499719639120539965592465463410484466900168 : Int) * 1 * 1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogH0)) = N3.frac (408809040937100992974593790290723270113889322508217939333876903068317885232008597426609931329188499719639120539965592465463410484466900168) (1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (70589682591168941565359410242839027718209359831163131054450495805652879121859142164907146812508383425076415513475329541027787478131206840383410546801 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (178979379528500870325928751142742996332116076683749851551373839382299474213288802771942046629375147049503132951880559705290763410802059641572235992583925528290701 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (336465968349 : Int) * (2105201796127911055382439284857043747748286244205450578865386658997332997891728581113286164878752916665788701715731125380206865328083314801 : Int) * (178979379528500870325928751142742996332116076683749851551373839382299474213288802771942046629375147049503132951880559705290763410802059641572235992583925528290701 : Int) = (708328760904231671915795002509124276619583219461823219121804915937843500544051632501761621935474074281462695922606990827570833740551386098668269233549 : Int) * 2535489223901 * 70589682591168941565359410242839027718209359831163131054450495805652879121859142164907146812508383425076415513475329541027787478131206840383410546801 := by decide +kernel
  have hBridge31 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogP6) = N3.frac (708328760904231671915795002509124276619583219461823219121804915937843500544051632501761621935474074281462695922606990827570833740551386098668269233549) (178979379528500870325928751142742996332116076683749851551373839382299474213288802771942046629375147049503132951880559705290763410802059641572235992583925528290701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2535489223901 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (336465968349 : Int) * (336465968349 : Int) * (6428705604518095309657801 : Int) = (113209347857030269785801 : Int) * 2535489223901 * 2535489223901 := by decide +kernel
  have hBridge36 : (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) = N3.frac (113209347857030269785801) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G014082P01LogY ^ 2) = (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogY) := pow_two q11EdgeS005G014082P01LogY
  have hBridge38 : (q11EdgeS005G014082P01LogY ^ 2) = N3.frac (113209347857030269785801) (6428705604518095309657801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6428705604518095309657801 - (113209347857030269785801 : Int) * 1) * (6428705604518095309657801 : Int) = (6315496256661065039872000 : Int) * 1 * 6428705604518095309657801 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G014082P01LogY ^ 2)) = N3.frac (6315496256661065039872000) (6428705604518095309657801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (178979379528500870325928751142742996332116076683749851551373839382299474213288802771942046629375147049503132951880559705290763410802059641572235992583925528290701 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6428705604518095309657801 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (175827557049332239088260840892356366109946244576809137387189697406469008990659587710242041094695281956696655162041080980682434682481913596908064373186255388672000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6315496256661065039872000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (708328760904231671915795002509124276619583219461823219121804915937843500544051632501761621935474074281462695922606990827570833740551386098668269233549 : Int) * 6428705604518095309657801 * (175827557049332239088260840892356366109946244576809137387189697406469008990659587710242041094695281956696655162041080980682434682481913596908064373186255388672000 : Int) = (708328760904231671915795002509124276619583219461823219121804915937843500544051632501761621935474074281462695922606990827570833740551386098668269233549 : Int) * 178979379528500870325928751142742996332116076683749851551373839382299474213288802771942046629375147049503132951880559705290763410802059641572235992583925528290701 * (6315496256661065039872000 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogP6) / ((1 : Rat) - (q11EdgeS005G014082P01LogY ^ 2))) = N3.frac (708328760904231671915795002509124276619583219461823219121804915937843500544051632501761621935474074281462695922606990827570833740551386098668269233549) (175827557049332239088260840892356366109946244576809137387189697406469008990659587710242041094695281956696655162041080980682434682481913596908064373186255388672000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (175827557049332239088260840892356366109946244576809137387189697406469008990659587710242041094695281956696655162041080980682434682481913596908064373186255388672000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (87913778524666119544130420446178183054973122288404568693594848703234504495329793855121020547347640978348327581020540490341217341240956798454032186593127694336000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (708328760904231671915795002509124276619583219461823219121804915937843500544051632501761621935474074281462695922606990827570833740551386098668269233549 : Int) * (87913778524666119544130420446178183054973122288404568693594848703234504495329793855121020547347640978348327581020540490341217341240956798454032186593127694336000 : Int) = (708328760904231671915795002509124276619583219461823219121804915937843500544051632501761621935474074281462695922606990827570833740551386098668269233549 : Int) * 1 * 175827557049332239088260840892356366109946244576809137387189697406469008990659587710242041094695281956696655162041080980682434682481913596908064373186255388672000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogP6) / ((1 : Rat) - (q11EdgeS005G014082P01LogY ^ 2)))) = N3.frac (708328760904231671915795002509124276619583219461823219121804915937843500544051632501761621935474074281462695922606990827570833740551386098668269233549) (87913778524666119544130420446178183054973122288404568693594848703234504495329793855121020547347640978348327581020540490341217341240956798454032186593127694336000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G014082P01LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G014082P01LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G014082P01LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G014082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((717988798063 : Int) * 1099511627776 - (1435977596125 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G014082P01LogUp - q11EdgeS005G014082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1435977596125 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1435977596125 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1435977596125 : Int) = (1 : Int) * 1099511627776 * (1435977596125 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G014082P01LogUp - q11EdgeS005G014082P01LogDown) / q11EdgeS005G014082P01LogDown) = N3.frac (1) (1435977596125) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (87913778524666119544130420446178183054973122288404568693594848703234504495329793855121020547347640978348327581020540490341217341240956798454032186593127694336000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((408809040937100992974593790290723270113889322508217939333876903068317885232008597426609931329188499719639120539965592465463410484466900168 : Int) * 87913778524666119544130420446178183054973122288404568693594848703234504495329793855121020547347640978348327581020540490341217341240956798454032186593127694336000 - (708328760904231671915795002509124276619583219461823219121804915937843500544051632501761621935474074281462695922606990827570833740551386098668269233549 : Int) * 1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555) * (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) = (258183196764954525387258264995601514952188162450042924191922432030285298769462264528858905993518198593265694479489159707417257778129873469034033273336965388280561 : Int) * 1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555 * 87913778524666119544130420446178183054973122288404568693594848703234504495329793855121020547347640978348327581020540490341217341240956798454032186593127694336000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogP6) / ((1 : Rat) - (q11EdgeS005G014082P01LogY ^ 2))))) = N3.frac (258183196764954525387258264995601514952188162450042924191922432030285298769462264528858905993518198593265694479489159707417257778129873469034033273336965388280561) (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G014082P01LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((258183196764954525387258264995601514952188162450042924191922432030285298769462264528858905993518198593265694479489159707417257778129873469034033273336965388280561 : Int) * 1 + (0 : Int) * 967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000) * (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) = (258183196764954525387258264995601514952188162450042924191922432030285298769462264528858905993518198593265694479489159707417257778129873469034033273336965388280561 : Int) * 967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogP6) / ((1 : Rat) - (q11EdgeS005G014082P01LogY ^ 2))))) + ((q11EdgeS005G014082P01LogK : Rat) * L2.lo)) = N3.frac (258183196764954525387258264995601514952188162450042924191922432030285298769462264528858905993518198593265694479489159707417257778129873469034033273336965388280561) (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (87913778524666119544130420446178183054973122288404568693594848703234504495329793855121020547347640978348327581020540490341217341240956798454032186593127694336000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((408809040937100992974593790290723270113889322508217939333876903068317885232008597426609931329188499719639120539965592465463410484466900168 : Int) * 87913778524666119544130420446178183054973122288404568693594848703234504495329793855121020547347640978348327581020540490341217341240956798454032186593127694336000 + (708328760904231671915795002509124276619583219461823219121804915937843500544051632501761621935474074281462695922606990827570833740551386098668269233549 : Int) * 1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555) * (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) = (258183196780537758127151361777749005007388896535673755020082542850965006920094821540828041908556954275846124113681339017714611576336431811326163767507667311418639 : Int) * 1531236065180722754492629275734171616735373583575827570848624596175732824460882176753246737595494712858285383828597718290109161752815709555 * 87913778524666119544130420446178183054973122288404568693594848703234504495329793855121020547347640978348327581020540490341217341240956798454032186593127694336000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogP6) / ((1 : Rat) - (q11EdgeS005G014082P01LogY ^ 2))))) = N3.frac (258183196780537758127151361777749005007388896535673755020082542850965006920094821540828041908556954275846124113681339017714611576336431811326163767507667311418639) (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1435977596125 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((258183196780537758127151361777749005007388896535673755020082542850965006920094821540828041908556954275846124113681339017714611576336431811326163767507667311418639 : Int) * 1435977596125 + (1 : Int) * 967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000) * (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) = (258183196781211202870565831262312346300171532924387214304849314271425035398267593805777105361276517662704757684872865049707303746023086776061991480373332306058511 : Int) * 967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 * 1435977596125 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogP6) / ((1 : Rat) - (q11EdgeS005G014082P01LogY ^ 2))))) + ((q11EdgeS005G014082P01LogUp - q11EdgeS005G014082P01LogDown) / q11EdgeS005G014082P01LogDown)) = N3.frac (258183196781211202870565831262312346300171532924387214304849314271425035398267593805777105361276517662704757684872865049707303746023086776061991480373332306058511) (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G014082P01LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((258183196781211202870565831262312346300171532924387214304849314271425035398267593805777105361276517662704757684872865049707303746023086776061991480373332306058511 : Int) * 1 + (0 : Int) * 967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000) * (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Int) = (258183196781211202870565831262312346300171532924387214304849314271425035398267593805777105361276517662704757684872865049707303746023086776061991480373332306058511 : Int) * 967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogP6) / ((1 : Rat) - (q11EdgeS005G014082P01LogY ^ 2))))) + ((q11EdgeS005G014082P01LogUp - q11EdgeS005G014082P01LogDown) / q11EdgeS005G014082P01LogDown)) + ((q11EdgeS005G014082P01LogK : Rat) * L2.hi)) = N3.frac (258183196781211202870565831262312346300171532924387214304849314271425035398267593805777105361276517662704757684872865049707303746023086776061991480373332306058511) (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Nat) := by decide +kernel
  have hInt113 : (293547353185 : Int) * 967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 ≤ (258183196764954525387258264995601514952188162450042924191922432030285298769462264528858905993518198593265694479489159707417257778129873469034033273336965388280561 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (258183196764954525387258264995601514952188162450042924191922432030285298769462264528858905993518198593265694479489159707417257778129873469034033273336965388280561 : Int) * 1099511627776 < ((293547353185 : Int)+1) * 967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogP6) / ((1 : Rat) - (q11EdgeS005G014082P01LogY ^ 2))))) + ((q11EdgeS005G014082P01LogK : Rat) * L2.lo))) = N3.frac (293547353185) 1099511627776 := root129_rdn_cert (293547353185 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 : Nat) := by decide +kernel
  have hInt117 : ((293547353205 : Int)-1) * 967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 < (258183196781211202870565831262312346300171532924387214304849314271425035398267593805777105361276517662704757684872865049707303746023086776061991480373332306058511 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (258183196781211202870565831262312346300171532924387214304849314271425035398267593805777105361276517662704757684872865049707303746023086776061991480373332306058511 : Int) * 1099511627776 ≤ (293547353205 : Int) * 967051563771327314985434624907960013604704345172450255629543335735579549448627732406331226020824050761831603391225945393753390753650524782994354052524404637696000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogP6) / ((1 : Rat) - (q11EdgeS005G014082P01LogY ^ 2))))) + ((q11EdgeS005G014082P01LogUp - q11EdgeS005G014082P01LogDown) / q11EdgeS005G014082P01LogDown)) + ((q11EdgeS005G014082P01LogK : Rat) * L2.hi))) = N3.frac (293547353205) 1099511627776 := root129_rup_cert (293547353205 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G014082P01LogPositive.lo = N3.frac (293547353185) (1099511627776) := by simp only [q11EdgeS005G014082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G014082P01LogPositive.hi = N3.frac (293547353205) (1099511627776) := by simp only [q11EdgeS005G014082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (293547353185 : Int) * 1099511627776 = (293547353185 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogP6) / ((1 : Rat) - (q11EdgeS005G014082P01LogY ^ 2))))) + ((q11EdgeS005G014082P01LogK : Rat) * L2.lo))) = q11EdgeS005G014082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (293547353205 : Int) * 1099511627776 = (293547353205 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P01LogY * q11EdgeS005G014082P01LogP6) / ((1 : Rat) - (q11EdgeS005G014082P01LogY ^ 2))))) + ((q11EdgeS005G014082P01LogUp - q11EdgeS005G014082P01LogDown) / q11EdgeS005G014082P01LogDown)) + ((q11EdgeS005G014082P01LogK : Rat) * L2.hi))) = q11EdgeS005G014082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G014082P01LogValue : QI := ⟨((293547353185 : Rat) / 1099511627776), ((293547353205 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G014082P01LogValue_exact : logI q11EdgeS005G014082P01LogArgument = q11EdgeS005G014082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082P01LogArgument q11EdgeS005G014082P01LogK q11EdgeS005G014082P01LogPositive q11EdgeS005G014082P01LogValue q11EdgeS005G014082P01LogK_exact q11EdgeS005G014082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P01LogArgument = N3.frac (16922978066790465667294204958892480443969) (12957730824799791598001104968000006250000) := by simp only [q11EdgeS005G014082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12957730824799791598001104968000006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12957730824799791598001104968000006250000 < (16922978066790465667294204958892480443969 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P01LogPositive.lo = N3.frac (293547353185) (1099511627776) := by simp only [q11EdgeS005G014082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082P01LogPositive.hi = N3.frac (293547353205) (1099511627776) := by simp only [q11EdgeS005G014082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082P01LogValue.lo = N3.frac (293547353185) (1099511627776) := by simp only [q11EdgeS005G014082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082P01LogValue.hi = N3.frac (293547353205) (1099511627776) := by simp only [q11EdgeS005G014082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (293547353185 : Int) * 1099511627776 = (293547353185 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082P01LogPositive.lo = q11EdgeS005G014082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (293547353205 : Int) * 1099511627776 = (293547353205 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082P01LogPositive.hi = q11EdgeS005G014082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082P01AtanMagnitude : Rat := ((40082605872561278687 : Rat) / 123759293684375000000)
def q11EdgeS005G014082P01AtanReduced : Rat := ((40082605872561278687 : Rat) / 123759293684375000000)
def q11EdgeS005G014082P01AtanRatio : Rat := ((36571129805870114748 : Rat) / 535119780610061278687)
def q11EdgeS005G014082P01AtanDown : Rat := ((18785692437 : Rat) / 274877906944)
def q11EdgeS005G014082P01AtanUp : Rat := ((75142769749 : Rat) / 1099511627776)
def q11EdgeS005G014082P01AtanIndex : Nat := 1
theorem q11EdgeS005G014082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082P01AtanArgument = q11EdgeS005G014082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082P01AtanArgument = N3.frac (40082605872561278687) (123759293684375000000) := by simp only [q11EdgeS005G014082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (123759293684375000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 123759293684375000000 ≤ (40082605872561278687 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G014082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P01AtanMagnitude = N3.frac (40082605872561278687) (123759293684375000000) := by simp only [q11EdgeS005G014082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (40082605872561278687 : Int) * 123759293684375000000 = (40082605872561278687 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P01AtanArgument = q11EdgeS005G014082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082P01AtanMagnitude = q11EdgeS005G014082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G014082P01AtanMagnitude = N3.frac (40082605872561278687) (123759293684375000000) := by simp only [q11EdgeS005G014082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (123759293684375000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (40082605872561278687 : Int) * 1 ≤ (1 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P01AtanReduced = N3.frac (40082605872561278687) (123759293684375000000) := by simp only [q11EdgeS005G014082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (40082605872561278687 : Int) * 123759293684375000000 = (40082605872561278687 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P01AtanMagnitude = q11EdgeS005G014082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P01AtanIndex_exact : atIdx q11EdgeS005G014082P01AtanReduced = q11EdgeS005G014082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G014082P01AtanReduced = N3.frac (40082605872561278687) (123759293684375000000) := by simp only [q11EdgeS005G014082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (123759293684375000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 123759293684375000000 ≤ (40082605872561278687 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (123759293684375000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (40082605872561278687 : Int) * 8 < (3 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G014082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G014082P01AtanIndex]
theorem q11EdgeS005G014082P01AtanRatio_exact : (q11EdgeS005G014082P01AtanReduced - (q11EdgeS005G014082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082P01AtanReduced * ((q11EdgeS005G014082P01AtanIndex : Rat) / 4)) = q11EdgeS005G014082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G014082P01AtanReduced = N3.frac (40082605872561278687) (123759293684375000000) := by simp only [q11EdgeS005G014082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G014082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G014082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G014082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((40082605872561278687 : Int) * 4 - (1 : Int) * 123759293684375000000) * (123759293684375000000 : Int) = (9142782451467528687 : Int) * 123759293684375000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082P01AtanReduced - ((q11EdgeS005G014082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (9142782451467528687) (123759293684375000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40082605872561278687 : Int) * (1 : Int) * (495037174737500000000 : Int) = (40082605872561278687 : Int) * 123759293684375000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P01AtanReduced * ((q11EdgeS005G014082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (40082605872561278687) (495037174737500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 495037174737500000000 + (40082605872561278687 : Int) * 1) * (495037174737500000000 : Int) = (535119780610061278687 : Int) * 1 * 495037174737500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082P01AtanReduced * ((q11EdgeS005G014082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (535119780610061278687) (495037174737500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (535119780610061278687 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (535119780610061278687 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (9142782451467528687 : Int) * 495037174737500000000 * (535119780610061278687 : Int) = (36571129805870114748 : Int) * 123759293684375000000 * (535119780610061278687 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082P01AtanReduced - ((q11EdgeS005G014082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P01AtanReduced * ((q11EdgeS005G014082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (36571129805870114748) (535119780610061278687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082P01AtanRatio = N3.frac (36571129805870114748) (535119780610061278687) := by simp only [q11EdgeS005G014082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (535119780610061278687 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (535119780610061278687 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (36571129805870114748 : Int) * 535119780610061278687 = (36571129805870114748 : Int) * 535119780610061278687 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082P01AtanReduced - ((q11EdgeS005G014082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P01AtanReduced * ((q11EdgeS005G014082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082P01AtanDown_exact : rdn q11EdgeS005G014082P01AtanRatio = q11EdgeS005G014082P01AtanDown := by
  have hBridge1 : q11EdgeS005G014082P01AtanRatio = N3.frac (36571129805870114748) (535119780610061278687) := by simp only [q11EdgeS005G014082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (535119780610061278687 : Nat) := by decide +kernel
  have hInt3 : (75142769748 : Int) * 535119780610061278687 ≤ (36571129805870114748 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (36571129805870114748 : Int) * 1099511627776 < ((75142769748 : Int)+1) * 535119780610061278687 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082P01AtanRatio) = N3.frac (75142769748) 1099511627776 := root129_rdn_cert (75142769748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (75142769748 : Int) * 274877906944 = (18785692437 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082P01AtanRatio) = q11EdgeS005G014082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082P01AtanUp_exact : rup q11EdgeS005G014082P01AtanRatio = q11EdgeS005G014082P01AtanUp := by
  have hBridge1 : q11EdgeS005G014082P01AtanRatio = N3.frac (36571129805870114748) (535119780610061278687) := by simp only [q11EdgeS005G014082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (535119780610061278687 : Nat) := by decide +kernel
  have hInt3 : ((75142769749 : Int)-1) * 535119780610061278687 < (36571129805870114748 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (36571129805870114748 : Int) * 1099511627776 ≤ (75142769749 : Int) * 535119780610061278687 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082P01AtanRatio) = N3.frac (75142769749) 1099511627776 := root129_rup_cert (75142769749 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P01AtanUp = N3.frac (75142769749) (1099511627776) := by simp only [q11EdgeS005G014082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (75142769749 : Int) * 1099511627776 = (75142769749 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082P01AtanRatio) = q11EdgeS005G014082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082P01AtanH0 : Rat := ((946638807807330139918818445336377852761783029465988599782240951786973028145353909352392451096681575863675938891431317 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G014082P01AtanH1 : Rat := ((12513093926556376973080213386027825093193297892130362288738184039384920870526342351246746986441 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G014082P01AtanH2 : Rat := ((33104245933692958873831558123463672635150176920131553456100254745498917 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G014082P01AtanH3 : Rat := ((62571640310937812047983591751568541836289731031 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G014082P01AtanH4 : Rat := ((827960380822019526619775 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G014082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P01AtanP1 : Rat := ((352902240337558998969 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G014082P01AtanP2 : Rat := ((124539991235268253850581658904953343062961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G014082P01AtanP3 : Rat := ((43950441918546128557744078268460906340754853132623155501087209 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G014082P01AtanP4 : Rat := ((15510209416880693489625461559477649973271841350069401683478884659505183861210087521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G014082P01AtanP5 : Rat := ((5473587651321901309804046250234042096255438120870328381404278119992912367344069271813318412593638765849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G014082P01AtanP6 : Rat := ((1931641344835496701638082698494457777797621057015121670736654569609625715238301660833692958229835861016112426537181023409681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G014082P01AtanH6_exact : hsum (-q11EdgeS005G014082P01AtanDown ^ 2) 6 0 = q11EdgeS005G014082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge8 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (-352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082P01AtanH5_exact : hsum (-q11EdgeS005G014082P01AtanDown ^ 2) 5 1 = q11EdgeS005G014082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge8 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (-352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-352902240337558998969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH6)) = q11EdgeS005G014082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P01AtanDown ^ 2) 5 0 q11EdgeS005G014082P01AtanH6 q11EdgeS005G014082P01AtanH5 q11EdgeS005G014082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_79c7c94062453eae : q11EdgeS005G014082P01AtanH4 = N3.frac (827960380822019526619775) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanH4_exact : hsum (-q11EdgeS005G014082P01AtanDown ^ 2) 4 2 = q11EdgeS005G014082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge8 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (-352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P01AtanH4 = N3.frac (827960380822019526619775) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_79c7c94062453eae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-352902240337558998969 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-352902240337558998969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH5) = N3.frac (-352902240337558998969) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-352902240337558998969 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827960380822019526619775 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH5)) = N3.frac (827960380822019526619775) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827960380822019526619775 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827960380822019526619775 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH5)) = q11EdgeS005G014082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P01AtanDown ^ 2) 4 1 q11EdgeS005G014082P01AtanH5 q11EdgeS005G014082P01AtanH4 q11EdgeS005G014082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b592f439eebb0f42 : q11EdgeS005G014082P01AtanH3 = N3.frac (62571640310937812047983591751568541836289731031) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanH3_exact : hsum (-q11EdgeS005G014082P01AtanDown ^ 2) 3 3 = q11EdgeS005G014082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge8 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (-352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P01AtanH3 = N3.frac (62571640310937812047983591751568541836289731031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b592f439eebb0f42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P01AtanH4 = N3.frac (827960380822019526619775) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_79c7c94062453eae
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-352902240337558998969 : Int) * (827960380822019526619775 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-32465452589203245511570129172749166364445775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH4) = N3.frac (-32465452589203245511570129172749166364445775) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-32465452589203245511570129172749166364445775 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62571640310937812047983591751568541836289731031 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH4)) = N3.frac (62571640310937812047983591751568541836289731031) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62571640310937812047983591751568541836289731031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62571640310937812047983591751568541836289731031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH4)) = q11EdgeS005G014082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P01AtanDown ^ 2) 3 2 q11EdgeS005G014082P01AtanH4 q11EdgeS005G014082P01AtanH3 q11EdgeS005G014082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5d0f78f6c59ac043 : q11EdgeS005G014082P01AtanH2 = N3.frac (33104245933692958873831558123463672635150176920131553456100254745498917) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanH2_exact : hsum (-q11EdgeS005G014082P01AtanDown ^ 2) 2 4 = q11EdgeS005G014082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge8 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (-352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P01AtanH2 = N3.frac (33104245933692958873831558123463672635150176920131553456100254745498917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5d0f78f6c59ac043
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P01AtanH3 = N3.frac (62571640310937812047983591751568541836289731031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b592f439eebb0f42
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-352902240337558998969 : Int) * (62571640310937812047983591751568541836289731031 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-22081672047325870639640892748902470954157001687686368123878616307039 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH3) = N3.frac (-22081672047325870639640892748902470954157001687686368123878616307039) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-22081672047325870639640892748902470954157001687686368123878616307039 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33104245933692958873831558123463672635150176920131553456100254745498917 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH3)) = N3.frac (33104245933692958873831558123463672635150176920131553456100254745498917) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33104245933692958873831558123463672635150176920131553456100254745498917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33104245933692958873831558123463672635150176920131553456100254745498917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH3)) = q11EdgeS005G014082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P01AtanDown ^ 2) 2 3 q11EdgeS005G014082P01AtanH3 q11EdgeS005G014082P01AtanH2 q11EdgeS005G014082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_51d07e75e4291657 : q11EdgeS005G014082P01AtanH1 = N3.frac (12513093926556376973080213386027825093193297892130362288738184039384920870526342351246746986441) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanH1_exact : hsum (-q11EdgeS005G014082P01AtanDown ^ 2) 1 5 = q11EdgeS005G014082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge8 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (-352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P01AtanH1 = N3.frac (12513093926556376973080213386027825093193297892130362288738184039384920870526342351246746986441) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_51d07e75e4291657
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P01AtanH2 = N3.frac (33104245933692958873831558123463672635150176920131553456100254745498917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5d0f78f6c59ac043
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-352902240337558998969 : Int) * (33104245933692958873831558123463672635150176920131553456100254745498917 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-11682562554685772777804018191314792961249137617268338393480376212689312005270586280993616573 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH2) = N3.frac (-11682562554685772777804018191314792961249137617268338393480376212689312005270586280993616573) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-11682562554685772777804018191314792961249137617268338393480376212689312005270586280993616573 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12513093926556376973080213386027825093193297892130362288738184039384920870526342351246746986441 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH2)) = N3.frac (12513093926556376973080213386027825093193297892130362288738184039384920870526342351246746986441) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12513093926556376973080213386027825093193297892130362288738184039384920870526342351246746986441 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12513093926556376973080213386027825093193297892130362288738184039384920870526342351246746986441 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH2)) = q11EdgeS005G014082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P01AtanDown ^ 2) 1 4 q11EdgeS005G014082P01AtanH2 q11EdgeS005G014082P01AtanH1 q11EdgeS005G014082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_81716b68dd988a84 : q11EdgeS005G014082P01AtanH0 = N3.frac (946638807807330139918818445336377852761783029465988599782240951786973028145353909352392451096681575863675938891431317) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanH0_exact : hsum (-q11EdgeS005G014082P01AtanDown ^ 2) 0 6 = q11EdgeS005G014082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge8 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (-352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P01AtanH0 = N3.frac (946638807807330139918818445336377852761783029465988599782240951786973028145353909352392451096681575863675938891431317) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_81716b68dd988a84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P01AtanH1 = N3.frac (12513093926556376973080213386027825093193297892130362288738184039384920870526342351246746986441) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_51d07e75e4291657
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-352902240337558998969 : Int) * (12513093926556376973080213386027825093193297892130362288738184039384920870526342351246746986441 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1471966293412016126645957073327854422948196729586210665264858252689651981297720984763330661486706743233547125326443 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH1) = N3.frac (-1471966293412016126645957073327854422948196729586210665264858252689651981297720984763330661486706743233547125326443) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1471966293412016126645957073327854422948196729586210665264858252689651981297720984763330661486706743233547125326443 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946638807807330139918818445336377852761783029465988599782240951786973028145353909352392451096681575863675938891431317 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH1)) = N3.frac (946638807807330139918818445336377852761783029465988599782240951786973028145353909352392451096681575863675938891431317) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946638807807330139918818445336377852761783029465988599782240951786973028145353909352392451096681575863675938891431317 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946638807807330139918818445336377852761783029465988599782240951786973028145353909352392451096681575863675938891431317 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P01AtanDown ^ 2)) * q11EdgeS005G014082P01AtanH1)) = q11EdgeS005G014082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P01AtanDown ^ 2) 0 5 q11EdgeS005G014082P01AtanH1 q11EdgeS005G014082P01AtanH0 q11EdgeS005G014082P01AtanH1_exact hBridge33
theorem q11EdgeS005G014082P01AtanP0_exact : (q11EdgeS005G014082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G014082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_506e555bff2691f9 : q11EdgeS005G014082P01AtanP1 = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanP1_exact : (q11EdgeS005G014082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G014082P01AtanP1 = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_506e555bff2691f9
  have hBridge2 : q11EdgeS005G014082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge10 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (352902240337558998969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P01AtanP0 * (q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (352902240337558998969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (352902240337558998969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P01AtanP0 * (q11EdgeS005G014082P01AtanDown ^ 2)) = q11EdgeS005G014082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P01AtanDown ^ 2) 0 q11EdgeS005G014082P01AtanP0 q11EdgeS005G014082P01AtanP1 q11EdgeS005G014082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7853ea318937eac2 : q11EdgeS005G014082P01AtanP2 = N3.frac (124539991235268253850581658904953343062961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanP2_exact : (q11EdgeS005G014082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G014082P01AtanP2 = N3.frac (124539991235268253850581658904953343062961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7853ea318937eac2
  have hBridge2 : q11EdgeS005G014082P01AtanP1 = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_506e555bff2691f9
  have hBridge3 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge10 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (352902240337558998969 : Int) * (352902240337558998969 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (124539991235268253850581658904953343062961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P01AtanP1 * (q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (124539991235268253850581658904953343062961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124539991235268253850581658904953343062961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (124539991235268253850581658904953343062961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P01AtanP1 * (q11EdgeS005G014082P01AtanDown ^ 2)) = q11EdgeS005G014082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P01AtanDown ^ 2) 1 q11EdgeS005G014082P01AtanP1 q11EdgeS005G014082P01AtanP2 q11EdgeS005G014082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_61fea4c40ce006fb : q11EdgeS005G014082P01AtanP3 = N3.frac (43950441918546128557744078268460906340754853132623155501087209) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanP3_exact : (q11EdgeS005G014082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G014082P01AtanP3 = N3.frac (43950441918546128557744078268460906340754853132623155501087209) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_61fea4c40ce006fb
  have hBridge2 : q11EdgeS005G014082P01AtanP2 = N3.frac (124539991235268253850581658904953343062961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7853ea318937eac2
  have hBridge3 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge10 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124539991235268253850581658904953343062961 : Int) * (352902240337558998969 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (43950441918546128557744078268460906340754853132623155501087209 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P01AtanP2 * (q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (43950441918546128557744078268460906340754853132623155501087209) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43950441918546128557744078268460906340754853132623155501087209 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (43950441918546128557744078268460906340754853132623155501087209 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P01AtanP2 * (q11EdgeS005G014082P01AtanDown ^ 2)) = q11EdgeS005G014082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P01AtanDown ^ 2) 2 q11EdgeS005G014082P01AtanP2 q11EdgeS005G014082P01AtanP3 q11EdgeS005G014082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_857e0a18ef343f3f : q11EdgeS005G014082P01AtanP4 = N3.frac (15510209416880693489625461559477649973271841350069401683478884659505183861210087521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanP4_exact : (q11EdgeS005G014082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G014082P01AtanP4 = N3.frac (15510209416880693489625461559477649973271841350069401683478884659505183861210087521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_857e0a18ef343f3f
  have hBridge2 : q11EdgeS005G014082P01AtanP3 = N3.frac (43950441918546128557744078268460906340754853132623155501087209) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_61fea4c40ce006fb
  have hBridge3 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge10 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43950441918546128557744078268460906340754853132623155501087209 : Int) * (352902240337558998969 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (15510209416880693489625461559477649973271841350069401683478884659505183861210087521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P01AtanP3 * (q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (15510209416880693489625461559477649973271841350069401683478884659505183861210087521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15510209416880693489625461559477649973271841350069401683478884659505183861210087521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (15510209416880693489625461559477649973271841350069401683478884659505183861210087521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P01AtanP3 * (q11EdgeS005G014082P01AtanDown ^ 2)) = q11EdgeS005G014082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P01AtanDown ^ 2) 3 q11EdgeS005G014082P01AtanP3 q11EdgeS005G014082P01AtanP4 q11EdgeS005G014082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dd1b10a31a6eb0b4 : q11EdgeS005G014082P01AtanP5 = N3.frac (5473587651321901309804046250234042096255438120870328381404278119992912367344069271813318412593638765849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanP5_exact : (q11EdgeS005G014082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G014082P01AtanP5 = N3.frac (5473587651321901309804046250234042096255438120870328381404278119992912367344069271813318412593638765849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dd1b10a31a6eb0b4
  have hBridge2 : q11EdgeS005G014082P01AtanP4 = N3.frac (15510209416880693489625461559477649973271841350069401683478884659505183861210087521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_857e0a18ef343f3f
  have hBridge3 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge10 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15510209416880693489625461559477649973271841350069401683478884659505183861210087521 : Int) * (352902240337558998969 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (5473587651321901309804046250234042096255438120870328381404278119992912367344069271813318412593638765849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P01AtanP4 * (q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (5473587651321901309804046250234042096255438120870328381404278119992912367344069271813318412593638765849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5473587651321901309804046250234042096255438120870328381404278119992912367344069271813318412593638765849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (5473587651321901309804046250234042096255438120870328381404278119992912367344069271813318412593638765849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P01AtanP4 * (q11EdgeS005G014082P01AtanDown ^ 2)) = q11EdgeS005G014082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P01AtanDown ^ 2) 4 q11EdgeS005G014082P01AtanP4 q11EdgeS005G014082P01AtanP5 q11EdgeS005G014082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_126c5321687ef032 : q11EdgeS005G014082P01AtanP6 = N3.frac (1931641344835496701638082698494457777797621057015121670736654569609625715238301660833692958229835861016112426537181023409681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanP6_exact : (q11EdgeS005G014082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G014082P01AtanP6 = N3.frac (1931641344835496701638082698494457777797621057015121670736654569609625715238301660833692958229835861016112426537181023409681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_126c5321687ef032
  have hBridge2 : q11EdgeS005G014082P01AtanP5 = N3.frac (5473587651321901309804046250234042096255438120870328381404278119992912367344069271813318412593638765849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dd1b10a31a6eb0b4
  have hBridge3 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18785692437 : Int) * (18785692437 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352902240337558998969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P01AtanDown ^ 2) = (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanDown) := pow_two q11EdgeS005G014082P01AtanDown
  have hBridge10 : (q11EdgeS005G014082P01AtanDown ^ 2) = N3.frac (352902240337558998969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5473587651321901309804046250234042096255438120870328381404278119992912367344069271813318412593638765849 : Int) * (352902240337558998969 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1931641344835496701638082698494457777797621057015121670736654569609625715238301660833692958229835861016112426537181023409681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P01AtanP5 * (q11EdgeS005G014082P01AtanDown ^ 2)) = N3.frac (1931641344835496701638082698494457777797621057015121670736654569609625715238301660833692958229835861016112426537181023409681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1931641344835496701638082698494457777797621057015121670736654569609625715238301660833692958229835861016112426537181023409681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1931641344835496701638082698494457777797621057015121670736654569609625715238301660833692958229835861016112426537181023409681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P01AtanP5 * (q11EdgeS005G014082P01AtanDown ^ 2)) = q11EdgeS005G014082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P01AtanDown ^ 2) 5 q11EdgeS005G014082P01AtanP5 q11EdgeS005G014082P01AtanP6 q11EdgeS005G014082P01AtanP5_exact hBridge19
def q11EdgeS005G014082P01AtanSeries : QI := ⟨((17467652158791580579996995169153345839909540344630631674459320353509161563287489597389954571096918251514808451801760599573420602228226858086435086630427 : Rat) / (5005 * 2 ^ 494)), ((17467652159024429501322920026312641009803484378747597422333915742484591240018526561876035881613719007874029749878204422654426467098427752396634930840037 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G014082P01AtanShifted : QI := ⟨((7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299 : Rat) / (477313995361328125 * 2 ^ 494)), ((7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G014082P01AtanPositive : QI := ⟨((7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299 : Rat) / (477313995361328125 * 2 ^ 494)), ((7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G014082P01AtanValue : QI := ⟨((344382997335 : Rat) / 1099511627776), ((344382997337 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8728af515ad92ec3 : q11EdgeS005G014082P01AtanSeries.lo = N3.frac (17467652158791580579996995169153345839909540344630631674459320353509161563287489597389954571096918251514808451801760599573420602228226858086435086630427) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e889e35696faed32 : q11EdgeS005G014082P01AtanSeries.hi = N3.frac (17467652159024429501322920026312641009803484378747597422333915742484591240018526561876035881613719007874029749878204422654426467098427752396634930840037) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanSeries_exact : atser q11EdgeS005G014082P01AtanRatio = q11EdgeS005G014082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082P01AtanRatio q11EdgeS005G014082P01AtanDown q11EdgeS005G014082P01AtanUp q11EdgeS005G014082P01AtanH0 q11EdgeS005G014082P01AtanP6 q11EdgeS005G014082P01AtanSeries
    q11EdgeS005G014082P01AtanDown_exact q11EdgeS005G014082P01AtanUp_exact q11EdgeS005G014082P01AtanH0_exact q11EdgeS005G014082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P01AtanDown = N3.frac (18785692437) (274877906944) := by simp only [q11EdgeS005G014082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P01AtanUp = N3.frac (75142769749) (1099511627776) := by simp only [q11EdgeS005G014082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P01AtanH0 = N3.frac (946638807807330139918818445336377852761783029465988599782240951786973028145353909352392451096681575863675938891431317) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_81716b68dd988a84
  have hBridge7 : q11EdgeS005G014082P01AtanP6 = N3.frac (1931641344835496701638082698494457777797621057015121670736654569609625715238301660833692958229835861016112426537181023409681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_126c5321687ef032
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (18785692437 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G014082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (18785692437 : Int) * (946638807807330139918818445336377852761783029465988599782240951786973028145353909352392451096681575863675938891431317 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (17783265492396858362635099462531691349601327019274170187657463694896220849953163071609622436422823435499498828251635455871849529 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanH0) = N3.frac (17783265492396858362635099462531691349601327019274170187657463694896220849953163071609622436422823435499498828251635455871849529) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18785692437 : Int) * (1931641344835496701638082698494457777797621057015121670736654569609625715238301660833692958229835861016112426537181023409681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (36287220202672699397100975660287886762788596407360916964592375966997035841152879162648044920198384442041766346341239650767164314282597 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanP6) = N3.frac (36287220202672699397100975660287886762788596407360916964592375966997035841152879162648044920198384442041766346341239650767164314282597) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (36287220202672699397100975660287886762788596407360916964592375966997035841152879162648044920198384442041766346341239650767164314282597 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (36287220202672699397100975660287886762788596407360916964592375966997035841152879162648044920198384442041766346341239650767164314282597 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanP6) / (13 : Rat)) = N3.frac (36287220202672699397100975660287886762788596407360916964592375966997035841152879162648044920198384442041766346341239650767164314282597) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((17783265492396858362635099462531691349601327019274170187657463694896220849953163071609622436422823435499498828251635455871849529 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (36287220202672699397100975660287886762788596407360916964592375966997035841152879162648044920198384442041766346341239650767164314282597 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (17467652158791580579996995169153345839909540344630631674459320353509161563287489597389954571096918251514808451801760599573420602228226858086435086630427 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanH0) - ((q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanP6) / (13 : Rat))) = N3.frac (17467652158791580579996995169153345839909540344630631674459320353509161563287489597389954571096918251514808451801760599573420602228226858086435086630427) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((17783265492396858362635099462531691349601327019274170187657463694896220849953163071609622436422823435499498828251635455871849529 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (36287220202672699397100975660287886762788596407360916964592375966997035841152879162648044920198384442041766346341239650767164314282597 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (17467652158791608521156551227131881607660798766303439021678554021415224299416984185107552258813873490509397004557780971733507284982757948802957084230117 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanH0) + ((q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanP6) / (13 : Rat))) = N3.frac (17467652158791608521156551227131881607660798766303439021678554021415224299416984185107552258813873490509397004557780971733507284982757948802957084230117) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((75142769749 : Int) * 274877906944 - (18785692437 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G014082P01AtanUp - q11EdgeS005G014082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((17467652158791608521156551227131881607660798766303439021678554021415224299416984185107552258813873490509397004557780971733507284982757948802957084230117 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (17467652159024429501322920026312641009803484378747597422333915742484591240018526561876035881613719007874029749878204422654426467098427752396634930840037 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanH0) + ((q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P01AtanUp - q11EdgeS005G014082P01AtanDown)) = N3.frac (17467652159024429501322920026312641009803484378747597422333915742484591240018526561876035881613719007874029749878204422654426467098427752396634930840037) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G014082P01AtanSeries.lo = N3.frac (17467652158791580579996995169153345839909540344630631674459320353509161563287489597389954571096918251514808451801760599573420602228226858086435086630427) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8728af515ad92ec3
  have hBridge52 : q11EdgeS005G014082P01AtanSeries.hi = N3.frac (17467652159024429501322920026312641009803484378747597422333915742484591240018526561876035881613719007874029749878204422654426467098427752396634930840037) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e889e35696faed32
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (17467652158791580579996995169153345839909540344630631674459320353509161563287489597389954571096918251514808451801760599573420602228226858086435086630427 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (17467652158791580579996995169153345839909540344630631674459320353509161563287489597389954571096918251514808451801760599573420602228226858086435086630427 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanH0) - ((q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanP6) / (13 : Rat))) = q11EdgeS005G014082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (17467652159024429501322920026312641009803484378747597422333915742484591240018526561876035881613719007874029749878204422654426467098427752396634930840037 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (17467652159024429501322920026312641009803484378747597422333915742484591240018526561876035881613719007874029749878204422654426467098427752396634930840037 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanH0) + ((q11EdgeS005G014082P01AtanDown * q11EdgeS005G014082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P01AtanUp - q11EdgeS005G014082P01AtanDown)) = q11EdgeS005G014082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_96ea3fe5cdda0a98 : q11EdgeS005G014082P01AtanShifted.lo = N3.frac (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00ca027f9f6f4daa : q11EdgeS005G014082P01AtanShifted.hi = N3.frac (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanShifted_exact : atanS q11EdgeS005G014082P01AtanReduced = q11EdgeS005G014082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082P01AtanReduced q11EdgeS005G014082P01AtanRatio q11EdgeS005G014082P01AtanIndex q11EdgeS005G014082P01AtanSeries q11EdgeS005G014082P01AtanShifted
    q11EdgeS005G014082P01AtanIndex_exact q11EdgeS005G014082P01AtanRatio_exact q11EdgeS005G014082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P01AtanSeries.lo = N3.frac (17467652158791580579996995169153345839909540344630631674459320353509161563287489597389954571096918251514808451801760599573420602228226858086435086630427) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8728af515ad92ec3
  have hBridge9 : q11EdgeS005G014082P01AtanSeries.hi = N3.frac (17467652159024429501322920026312641009803484378747597422333915742484591240018526561876035881613719007874029749878204422654426467098427752396634930840037) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e889e35696faed32
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (17467652158791580579996995169153345839909540344630631674459320353509161563287489597389954571096918251514808451801760599573420602228226858086435086630427 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G014082P01AtanSeries.lo) = N3.frac (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (17467652159024429501322920026312641009803484378747597422333915742484591240018526561876035881613719007874029749878204422654426467098427752396634930840037 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G014082P01AtanSeries.hi) = N3.frac (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082P01AtanShifted.lo = N3.frac (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96ea3fe5cdda0a98
  have hBridge21 : q11EdgeS005G014082P01AtanShifted.hi = N3.frac (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00ca027f9f6f4daa
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G014082P01AtanSeries.lo) = q11EdgeS005G014082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G014082P01AtanSeries.hi) = q11EdgeS005G014082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7ad72f175c3499a8 : q11EdgeS005G014082P01AtanPositive.lo = N3.frac (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e82f24e9fbc87756 : q11EdgeS005G014082P01AtanPositive.hi = N3.frac (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P01AtanPositive_exact : atanP q11EdgeS005G014082P01AtanMagnitude = q11EdgeS005G014082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082P01AtanMagnitude q11EdgeS005G014082P01AtanReduced q11EdgeS005G014082P01AtanShifted q11EdgeS005G014082P01AtanPositive
    q11EdgeS005G014082P01AtanReduced_exact q11EdgeS005G014082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P01AtanMagnitude = N3.frac (40082605872561278687) (123759293684375000000) := by simp only [q11EdgeS005G014082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (123759293684375000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (40082605872561278687 : Int) * 1 ≤ (1 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P01AtanShifted.lo = N3.frac (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96ea3fe5cdda0a98
  have hBridge10 : q11EdgeS005G014082P01AtanShifted.hi = N3.frac (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00ca027f9f6f4daa
  have hBridge11 : q11EdgeS005G014082P01AtanPositive.lo = N3.frac (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ad72f175c3499a8
  have hBridge12 : q11EdgeS005G014082P01AtanPositive.hi = N3.frac (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e82f24e9fbc87756
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G014082P01AtanShifted.lo = q11EdgeS005G014082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G014082P01AtanShifted.hi = q11EdgeS005G014082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G014082P01AtanValue_exact : atanI q11EdgeS005G014082P01AtanArgument = q11EdgeS005G014082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082P01AtanArgument q11EdgeS005G014082P01AtanMagnitude q11EdgeS005G014082P01AtanPositive q11EdgeS005G014082P01AtanValue
    q11EdgeS005G014082P01AtanMagnitude_exact q11EdgeS005G014082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P01AtanArgument = N3.frac (40082605872561278687) (123759293684375000000) := by simp only [q11EdgeS005G014082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (123759293684375000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 123759293684375000000 ≤ (40082605872561278687 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G014082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P01AtanPositive.lo = N3.frac (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ad72f175c3499a8
  have hBridge10 : q11EdgeS005G014082P01AtanPositive.hi = N3.frac (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e82f24e9fbc87756
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (344382997335 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18376645293620202816174189990182371909022029600626807366211084621947672309977751326661497246941003980178944824993540568032497822496865769143529142505510712524379521024 rfl
  have hInt13 : (7646521281465714203956313052533243806628948705530582018800383156531617089925769287464819734904481842919045334126245131168016924014037510751405911036721344737548416299 : Int) * 1099511627776 < ((344382997335 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6036403916272830180802207095934498966402554311932849836992166288872617616261196999435584074672710575531889222291834662579560174807568399540818249494489287475620478975 rfl
  have hBridge14 : (rdn q11EdgeS005G014082P01AtanPositive.lo) = N3.frac (344382997335) 1099511627776 := root129_rdn_cert (344382997335 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((344382997337 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18379575190237331072754460897431123078236801186829704367689791666324904011696465802625385010454677299508907925277933473812707268032073331431817352571031043144740241407 rfl
  have hInt17 : (7646521281487920407592282558503774422364068952907635034297207378999931525785559899211356679971956149593900829670134393382714450498481851139368751187672719483608517333 : Int) * 1099511627776 ≤ (344382997337 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6033474019655701924221936188685747797187782725729952835513459244495385914542482523471696311159037256201926122007441756799350729272360837252530039428968956855259758592 rfl
  have hBridge18 : (rup q11EdgeS005G014082P01AtanPositive.hi) = N3.frac (344382997337) 1099511627776 := root129_rup_cert (344382997337 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G014082P01AtanValue.lo = N3.frac (344382997335) (1099511627776) := by simp only [q11EdgeS005G014082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G014082P01AtanValue.hi = N3.frac (344382997337) (1099511627776) := by simp only [q11EdgeS005G014082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (344382997335 : Int) * 1099511627776 = (344382997335 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G014082P01AtanPositive.lo) = q11EdgeS005G014082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (344382997337 : Int) * 1099511627776 = (344382997337 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G014082P01AtanPositive.hi) = q11EdgeS005G014082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G014082P01 : EV := ⟨⟨((9734467419 : Rat) / 274877906944), ((38937869683 : Rat) / 1099511627776)⟩, ⟨((293547353185 : Rat) / 2199023255552), ((293547353205 : Rat) / 2199023255552)⟩, ⟨((344382997335 : Rat) / 1099511627776), ((344382997337 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G014082P01AtU_exact : edge q11EdgeS005G014082P01U q11EdgeS005G014082Y = q11EdgeS005G014082P01 := by
  refine q11Edge082_exact q11EdgeS005G014082P01U q11EdgeS005G014082Y q11EdgeS005G014082P01LogArgument q11EdgeS005G014082P01AtanArgument q11EdgeS005G014082P01LogValue q11EdgeS005G014082P01AtanValue q11EdgeS005G014082P01
    q11EdgeS005G014082P01LogArgument_exact q11EdgeS005G014082P01AtanArgument_exact q11EdgeS005G014082P01LogValue_exact q11EdgeS005G014082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P01U = N3.frac (40082605872561278687) (113832028993600002500) := by simp only [q11EdgeS005G014082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (113832028993600002500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 113832028993600002500 ≤ (40082605872561278687 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G014082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082P01LogValue.lo = N3.frac (293547353185) (1099511627776) := by simp only [q11EdgeS005G014082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082P01LogValue.hi = N3.frac (293547353205) (1099511627776) := by simp only [q11EdgeS005G014082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (293547353185 : Int) * (2199023255552 : Int) = (293547353185 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.lo) = N3.frac (293547353185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (293547353205 : Int) * (2199023255552 : Int) = (293547353205 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.hi) = N3.frac (293547353205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082P01AtanValue.lo = N3.frac (344382997335) (1099511627776) := by simp only [q11EdgeS005G014082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082P01AtanValue.hi = N3.frac (344382997337) (1099511627776) := by simp only [q11EdgeS005G014082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((293547353185 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1905475902367 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1905475902367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (40082605872561278687 : Int) * (-1905475902367 : Int) * (250319278983595931670025338880000 : Int) = (-76376439594239515911614689952129 : Int) * 113832028993600002500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.lo) - (1 : Rat))) = N3.frac (-76376439594239515911614689952129) (250319278983595931670025338880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (344382997335 : Int) * (3128990987294949145875316736 : Int) = (1065514912677189948903515625 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082P01AtanValue.lo) = N3.frac (1065514912677189948903515625) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-76376439594239515911614689952129 : Int) * 3128990987294949145875316736 + (1065514912677189948903515625 : Int) * 250319278983595931670025338880000) * (250319278983595931670025338880000 : Int) = (8864753419935680000666560047871 : Int) * 250319278983595931670025338880000 * 3128990987294949145875316736 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P01AtanValue.lo)) = N3.frac (8864753419935680000666560047871) (250319278983595931670025338880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((293547353205 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1905475902347 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1905475902347) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (40082605872561278687 : Int) * (-1905475902347 : Int) * (250319278983595931670025338880000 : Int) = (-76376439593437863794163464378389 : Int) * 113832028993600002500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.hi) - (1 : Rat))) = N3.frac (-76376439593437863794163464378389) (250319278983595931670025338880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (344382997337 : Int) * (3128990987294949145875316736 : Int) = (1065514912683377913587734375 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082P01AtanValue.hi) = N3.frac (1065514912683377913587734375) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-76376439593437863794163464378389 : Int) * 3128990987294949145875316736 + (1065514912683377913587734375 : Int) * 250319278983595931670025338880000) * (250319278983595931670025338880000 : Int) = (8864753421232369292855285621611 : Int) * 250319278983595931670025338880000 * 3128990987294949145875316736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P01AtanValue.hi)) = N3.frac (8864753421232369292855285621611) (250319278983595931670025338880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (250319278983595931670025338880000 : Nat) := by decide +kernel
  have hInt79 : (38937869676 : Int) * 250319278983595931670025338880000 ≤ (8864753419935680000666560047871 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8864753419935680000666560047871 : Int) * 1099511627776 < ((38937869676 : Int)+1) * 250319278983595931670025338880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P01AtanValue.lo))) = N3.frac (38937869676) 1099511627776 := root129_rdn_cert (38937869676 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (250319278983595931670025338880000 : Nat) := by decide +kernel
  have hInt83 : ((38937869683 : Int)-1) * 250319278983595931670025338880000 < (8864753421232369292855285621611 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (8864753421232369292855285621611 : Int) * 1099511627776 ≤ (38937869683 : Int) * 250319278983595931670025338880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P01AtanValue.hi))) = N3.frac (38937869683) 1099511627776 := root129_rup_cert (38937869683 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082P01.g.lo = N3.frac (9734467419) (274877906944) := by simp only [q11EdgeS005G014082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (38937869676 : Int) * 274877906944 = (9734467419 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P01AtanValue.lo))) = q11EdgeS005G014082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082P01.g.hi = N3.frac (38937869683) (1099511627776) := by simp only [q11EdgeS005G014082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (38937869683 : Int) * 1099511627776 = (38937869683 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P01AtanValue.hi))) = q11EdgeS005G014082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082P01.l.lo = N3.frac (293547353185) (2199023255552) := by simp only [q11EdgeS005G014082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (293547353185 : Int) * 2199023255552 = (293547353185 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.lo) = q11EdgeS005G014082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082P01.l.hi = N3.frac (293547353205) (2199023255552) := by simp only [q11EdgeS005G014082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (293547353205 : Int) * 2199023255552 = (293547353205 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P01LogValue.hi) = q11EdgeS005G014082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082P01.a.lo = N3.frac (344382997335) (1099511627776) := by simp only [q11EdgeS005G014082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (344382997335 : Int) * 1099511627776 = (344382997335 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082P01AtanValue.lo = q11EdgeS005G014082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082P01.a.hi = N3.frac (344382997337) (1099511627776) := by simp only [q11EdgeS005G014082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (344382997337 : Int) * 1099511627776 = (344382997337 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082P01AtanValue.hi = q11EdgeS005G014082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082P01_exact : edge (q11EdgeS005G014082X - pinnedEdge 1) q11EdgeS005G014082Y = q11EdgeS005G014082P01 := by
  rw [q11EdgeS005G014082P01U_exact]
  exact q11EdgeS005G014082P01AtU_exact

end Li2Lean.P0.Q11Data
end
