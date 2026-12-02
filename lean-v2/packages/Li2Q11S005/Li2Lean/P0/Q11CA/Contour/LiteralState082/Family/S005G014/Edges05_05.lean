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

def q11EdgeS005G014082P05U : Rat := ((-16833408624238722563 : Rat) / 113832028993600002500)
def q11EdgeS005G014082P05LogArgument : Rat := ((15599726419165976364396692780086085288969 : Rat) / 12957730824799791598001104968000006250000)
def q11EdgeS005G014082P05AtanArgument : Rat := ((-16833408624238722563 : Rat) / 123759293684375000000)
theorem q11EdgeS005G014082P05U_exact : q11EdgeS005G014082X - pinnedEdge 5 = q11EdgeS005G014082P05U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 32 - (28 : Int) * 227664057987200005000) * (113832028993600002500 : Int) = (-16833408624238722563 : Int) * 227664057987200005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X - pinnedEdge 5) = N3.frac (-16833408624238722563) (113832028993600002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082P05U = N3.frac (-16833408624238722563) (113832028993600002500) := by simp only [q11EdgeS005G014082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-16833408624238722563 : Int) * 113832028993600002500 = (-16833408624238722563 : Int) * 113832028993600002500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X - pinnedEdge 5) = q11EdgeS005G014082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082P05LogArgument_exact : q11EdgeS005G014082P05U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082P05LogArgument := by
  have hBridge1 : q11EdgeS005G014082P05U = N3.frac (-16833408624238722563) (113832028993600002500) := by simp only [q11EdgeS005G014082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16833408624238722563 : Int) * (-16833408624238722563 : Int) * (12957730824799791598001104968000006250000 : Int) = (283363645910594602277552155086085288969 : Int) * 113832028993600002500 * 113832028993600002500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P05U * q11EdgeS005G014082P05U) = N3.frac (283363645910594602277552155086085288969) (12957730824799791598001104968000006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05U ^ 2) = (q11EdgeS005G014082P05U * q11EdgeS005G014082P05U) := pow_two q11EdgeS005G014082P05U
  have hBridge8 : (q11EdgeS005G014082P05U ^ 2) = N3.frac (283363645910594602277552155086085288969) (12957730824799791598001104968000006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((283363645910594602277552155086085288969 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 12957730824799791598001104968000006250000) * (12957730824799791598001104968000006250000 : Int) = (15599726419165976364396692780086085288969 : Int) * 12957730824799791598001104968000006250000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082P05U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (15599726419165976364396692780086085288969) (12957730824799791598001104968000006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082P05LogArgument = N3.frac (15599726419165976364396692780086085288969) (12957730824799791598001104968000006250000) := by simp only [q11EdgeS005G014082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15599726419165976364396692780086085288969 : Int) * 12957730824799791598001104968000006250000 = (15599726419165976364396692780086085288969 : Int) * 12957730824799791598001104968000006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082P05U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082P05AtanArgument_exact : q11EdgeS005G014082P05U / q11EdgeS005G014082Y = q11EdgeS005G014082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G014082P05U = N3.frac (-16833408624238722563) (113832028993600002500) := by simp only [q11EdgeS005G014082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16833408624238722563 : Int) * 45532811597440001 * (123759293684375000000 : Int) = (-16833408624238722563 : Int) * 113832028993600002500 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P05U / q11EdgeS005G014082Y) = N3.frac (-16833408624238722563) (123759293684375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082P05AtanArgument = N3.frac (-16833408624238722563) (123759293684375000000) := by simp only [q11EdgeS005G014082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-16833408624238722563 : Int) * 123759293684375000000 = (-16833408624238722563 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P05U / q11EdgeS005G014082Y) = q11EdgeS005G014082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082P05LogK : Int := 0
def q11EdgeS005G014082P05LogDown : Rat := ((661847387475 : Rat) / 549755813888)
def q11EdgeS005G014082P05LogUp : Rat := ((1323694774951 : Rat) / 1099511627776)
def q11EdgeS005G014082P05LogY : Rat := ((112091573587 : Rat) / 1211603201363)
theorem q11EdgeS005G014082P05LogK_exact : logRed q11EdgeS005G014082P05LogArgument = q11EdgeS005G014082P05LogK := by
  have hBridge1 : q11EdgeS005G014082P05LogArgument = N3.frac (15599726419165976364396692780086085288969) (12957730824799791598001104968000006250000) := by simp only [q11EdgeS005G014082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (12957730824799791598001104968000006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3592455957988077186232436208976809767129 : Int) * 15599726419165976364396692780086085288969 + (-4324933962222719089827271311246726886650 : Int) * 12957730824799791598001104968000006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082P05LogArgument.num = (15599726419165976364396692780086085288969 : Int) ∧ q11EdgeS005G014082P05LogArgument.den = (12957730824799791598001104968000006250000 : Nat) := N3.canonical hInt2 (3592455957988077186232436208976809767129) (-4324933962222719089827271311246726886650) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 15599726419165976364396692780086085288969 := by decide +kernel
  have hInt6 : (15599726419165976364396692780086085288969 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 15599726419165976364396692780086085288969 = 133 := N3.log2 hInt5 hInt6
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
  have hInt21 : (15599726419165976364396692780086085288969 : Int) * 1 * (12957730824799791598001104968000006250000 : Int) = (15599726419165976364396692780086085288969 : Int) * 12957730824799791598001104968000006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P05LogArgument / pow2z (0 : Int)) = N3.frac (15599726419165976364396692780086085288969) (12957730824799791598001104968000006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (15599726419165976364396692780086085288969 : Int) * 3 ≤ (4 : Int) * 12957730824799791598001104968000006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G014082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (12957730824799791598001104968000006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 12957730824799791598001104968000006250000 ≤ (15599726419165976364396692780086085288969 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G014082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 133 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15599726419165976364396692780086085288969 : Int) - (Nat.log2 12957730824799791598001104968000006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G014082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G014082P05LogDown_exact : rdn (q11EdgeS005G014082P05LogArgument / pow2z q11EdgeS005G014082P05LogK) = q11EdgeS005G014082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G014082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P05LogArgument = N3.frac (15599726419165976364396692780086085288969) (12957730824799791598001104968000006250000) := by simp only [q11EdgeS005G014082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15599726419165976364396692780086085288969 : Int) * 1 * (12957730824799791598001104968000006250000 : Int) = (15599726419165976364396692780086085288969 : Int) * 12957730824799791598001104968000006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P05LogArgument / pow2z q11EdgeS005G014082P05LogK) = N3.frac (15599726419165976364396692780086085288969) (12957730824799791598001104968000006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12957730824799791598001104968000006250000 : Nat) := by decide +kernel
  have hInt17 : (1323694774950 : Int) * 12957730824799791598001104968000006250000 ≤ (15599726419165976364396692780086085288969 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (15599726419165976364396692780086085288969 : Int) * 1099511627776 < ((1323694774950 : Int)+1) * 12957730824799791598001104968000006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082P05LogArgument / pow2z q11EdgeS005G014082P05LogK)) = N3.frac (1323694774950) 1099511627776 := root129_rdn_cert (1323694774950 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P05LogDown = N3.frac (661847387475) (549755813888) := by simp only [q11EdgeS005G014082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1323694774950 : Int) * 549755813888 = (661847387475 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082P05LogArgument / pow2z q11EdgeS005G014082P05LogK)) = q11EdgeS005G014082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P05LogUp_exact : rup (q11EdgeS005G014082P05LogArgument / pow2z q11EdgeS005G014082P05LogK) = q11EdgeS005G014082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G014082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P05LogArgument = N3.frac (15599726419165976364396692780086085288969) (12957730824799791598001104968000006250000) := by simp only [q11EdgeS005G014082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12957730824799791598001104968000006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15599726419165976364396692780086085288969 : Int) * 1 * (12957730824799791598001104968000006250000 : Int) = (15599726419165976364396692780086085288969 : Int) * 12957730824799791598001104968000006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P05LogArgument / pow2z q11EdgeS005G014082P05LogK) = N3.frac (15599726419165976364396692780086085288969) (12957730824799791598001104968000006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12957730824799791598001104968000006250000 : Nat) := by decide +kernel
  have hInt17 : ((1323694774951 : Int)-1) * 12957730824799791598001104968000006250000 < (15599726419165976364396692780086085288969 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (15599726419165976364396692780086085288969 : Int) * 1099511627776 ≤ (1323694774951 : Int) * 12957730824799791598001104968000006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082P05LogArgument / pow2z q11EdgeS005G014082P05LogK)) = N3.frac (1323694774951) 1099511627776 := root129_rup_cert (1323694774951 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P05LogUp = N3.frac (1323694774951) (1099511627776) := by simp only [q11EdgeS005G014082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1323694774951 : Int) * 1099511627776 = (1323694774951 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082P05LogArgument / pow2z q11EdgeS005G014082P05LogK)) = q11EdgeS005G014082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P05LogY_exact : logCoordinate q11EdgeS005G014082P05LogDown = q11EdgeS005G014082P05LogY := by
  have hBridge1 : q11EdgeS005G014082P05LogDown = N3.frac (661847387475) (549755813888) := by simp only [q11EdgeS005G014082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((661847387475 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (112091573587 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082P05LogDown - (1 : Rat)) = N3.frac (112091573587) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((661847387475 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1211603201363 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P05LogDown + (1 : Rat)) = N3.frac (1211603201363) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (112091573587 : Int) * 549755813888 * (1211603201363 : Int) = (112091573587 : Int) * 549755813888 * (1211603201363 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082P05LogDown - (1 : Rat)) / (q11EdgeS005G014082P05LogDown + (1 : Rat))) = N3.frac (112091573587) (1211603201363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082P05LogDown = ((q11EdgeS005G014082P05LogDown - (1 : Rat)) / (q11EdgeS005G014082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082P05LogDown = N3.frac (112091573587) (1211603201363) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (112091573587 : Int) * 1211603201363 = (112091573587 : Int) * 1211603201363 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082P05LogDown = q11EdgeS005G014082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082P05LogH0 : Rat := ((3384176369338538259785110355716018168834778038528190182800454725470826177305091122078302056768712188086794563997432954099156 : Rat) / 3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255)
def q11EdgeS005G014082P05LogH1 : Rat := ((770203481049605198571291640574184819527418937580400843444944222155795264408620671036385838359878629 : Rat) / 2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895)
def q11EdgeS005G014082P05LogH2 : Rat := ((315110139453028290494804467878534070277282106051234807572133526790934276256 : Rat) / 1565913152966803694944706112976077379953431722850264445604405070862766366455)
def q11EdgeS005G014082P05LogH3 : Rat := ((214772408086602790072817916492196870098409790630879 : Rat) / 1493395654661398998826733738752929219099738769351173)
def q11EdgeS005G014082P05LogH4 : Rat := ((16260886180906662100054580 : Rat) / 145330249437753962180719131)
def q11EdgeS005G014082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P05LogP1 : Rat := ((12564520869209836046569 : Rat) / 1467982317553070325057769)
def q11EdgeS005G014082P05LogP2 : Rat := ((157867184672809493933413343863361707536671761 : Rat) / 2154972084648483403790380575401052264213187257361)
def q11EdgeS005G014082P05LogP3 : Rat := ((1983525536384918049302421431371358304248025301523036722916463238009 : Rat) / 3163460915084451908979204268638540161522084288586392819402838526995487609)
def q11EdgeS005G014082P05LogP4 : Rat := ((24922047996518936804138711334400954244038469231689185897033951098051590639328633054841121 : Rat) / 4643904685614230320631670580441807247235867906681901064455980811707844485636608237309105248684321)
def q11EdgeS005G014082P05LogP5 : Rat := ((313133592155711364853285404904971245876236472266843266745231769435418390028074484425353173812444903197052163849 : Rat) / 6817169962883540268262491600097559811075161170734476484236054602916044273418080290458353385957435929761909938985569539849)
def q11EdgeS005G014082P05LogP6 : Rat := ((3934373553491076856265481696196302726733190914344983867377639874028487251884072079576695467793127351916426871941371199617940982284081 : Rat) / 10007484961266957851512832628208595929841180670227543301962355794440661696937210206848670084273577045986755953170836821474053741112644247672536881)
theorem q11EdgeS005G014082P05LogH6_exact : hsum (q11EdgeS005G014082P05LogY ^ 2) 6 0 = q11EdgeS005G014082P05LogH6 := by
  have hBridge1 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge8 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082P05LogH5_exact : hsum (q11EdgeS005G014082P05LogY ^ 2) 5 1 = q11EdgeS005G014082P05LogH5 := by
  have hBridge1 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge8 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12564520869209836046569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1467982317553070325057769 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH6)) = q11EdgeS005G014082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P05LogY ^ 2) 5 0 q11EdgeS005G014082P05LogH6 q11EdgeS005G014082P05LogH5 q11EdgeS005G014082P05LogH6_exact hBridge32
theorem q11EdgeS005G014082P05LogH4_exact : hsum (q11EdgeS005G014082P05LogY ^ 2) 4 2 = q11EdgeS005G014082P05LogH4 := by
  have hBridge1 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge8 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P05LogH4 = N3.frac (16260886180906662100054580) (145330249437753962180719131) := by simp only [q11EdgeS005G014082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16147805493083773575635459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12564520869209836046569 : Int) * (1 : Int) * (16147805493083773575635459 : Int) = (12564520869209836046569 : Int) * 1467982317553070325057769 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH5) = N3.frac (12564520869209836046569) (16147805493083773575635459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16147805493083773575635459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (145330249437753962180719131 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16147805493083773575635459 + (12564520869209836046569 : Int) * 9) * (145330249437753962180719131 : Int) = (16260886180906662100054580 : Int) * 9 * 16147805493083773575635459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH5)) = N3.frac (16260886180906662100054580) (145330249437753962180719131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145330249437753962180719131 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (145330249437753962180719131 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16260886180906662100054580 : Int) * 145330249437753962180719131 = (16260886180906662100054580 : Int) * 145330249437753962180719131 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH5)) = q11EdgeS005G014082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P05LogY ^ 2) 4 1 q11EdgeS005G014082P05LogH5 q11EdgeS005G014082P05LogH4 q11EdgeS005G014082P05LogH5_exact hBridge32
theorem q11EdgeS005G014082P05LogH3_exact : hsum (q11EdgeS005G014082P05LogY ^ 2) 3 3 = q11EdgeS005G014082P05LogH3 := by
  have hBridge1 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge8 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P05LogH3 = N3.frac (214772408086602790072817916492196870098409790630879) (1493395654661398998826733738752929219099738769351173) := by simp only [q11EdgeS005G014082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P05LogH4 = N3.frac (16260886180906662100054580) (145330249437753962180719131) := by simp only [q11EdgeS005G014082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (145330249437753962180719131 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (213342236380199856975247676964704174157105538478739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12564520869209836046569 : Int) * (16260886180906662100054580 : Int) * (213342236380199856975247676964704174157105538478739 : Int) = (204310243771847585367177075356099420186321736020 : Int) * 1467982317553070325057769 * 145330249437753962180719131 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH4) = N3.frac (204310243771847585367177075356099420186321736020) (213342236380199856975247676964704174157105538478739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (213342236380199856975247676964704174157105538478739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1493395654661398998826733738752929219099738769351173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 213342236380199856975247676964704174157105538478739 + (204310243771847585367177075356099420186321736020 : Int) * 7) * (1493395654661398998826733738752929219099738769351173 : Int) = (214772408086602790072817916492196870098409790630879 : Int) * 7 * 213342236380199856975247676964704174157105538478739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH4)) = N3.frac (214772408086602790072817916492196870098409790630879) (1493395654661398998826733738752929219099738769351173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1493395654661398998826733738752929219099738769351173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1493395654661398998826733738752929219099738769351173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (214772408086602790072817916492196870098409790630879 : Int) * 1493395654661398998826733738752929219099738769351173 = (214772408086602790072817916492196870098409790630879 : Int) * 1493395654661398998826733738752929219099738769351173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH4)) = q11EdgeS005G014082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P05LogY ^ 2) 3 2 q11EdgeS005G014082P05LogH4 q11EdgeS005G014082P05LogH3 q11EdgeS005G014082P05LogH4_exact hBridge32
theorem q11EdgeS005G014082P05LogH2_exact : hsum (q11EdgeS005G014082P05LogY ^ 2) 2 4 = q11EdgeS005G014082P05LogH2 := by
  have hBridge1 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge8 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P05LogH2 = N3.frac (315110139453028290494804467878534070277282106051234807572133526790934276256) (1565913152966803694944706112976077379953431722850264445604405070862766366455) := by simp only [q11EdgeS005G014082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P05LogH3 = N3.frac (214772408086602790072817916492196870098409790630879) (1493395654661398998826733738752929219099738769351173) := by simp only [q11EdgeS005G014082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1493395654661398998826733738752929219099738769351173 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (313182630593360738988941222595215475990686344570052889120881014172553273291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12564520869209836046569 : Int) * (214772408086602790072817916492196870098409790630879 : Int) * (313182630593360738988941222595215475990686344570052889120881014172553273291 : Int) = (385501771933510301172649056663718857319152296236383690250502523676200593 : Int) * 1467982317553070325057769 * 1493395654661398998826733738752929219099738769351173 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH3) = N3.frac (385501771933510301172649056663718857319152296236383690250502523676200593) (313182630593360738988941222595215475990686344570052889120881014172553273291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (313182630593360738988941222595215475990686344570052889120881014172553273291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1565913152966803694944706112976077379953431722850264445604405070862766366455 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 313182630593360738988941222595215475990686344570052889120881014172553273291 + (385501771933510301172649056663718857319152296236383690250502523676200593 : Int) * 5) * (1565913152966803694944706112976077379953431722850264445604405070862766366455 : Int) = (315110139453028290494804467878534070277282106051234807572133526790934276256 : Int) * 5 * 313182630593360738988941222595215475990686344570052889120881014172553273291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH3)) = N3.frac (315110139453028290494804467878534070277282106051234807572133526790934276256) (1565913152966803694944706112976077379953431722850264445604405070862766366455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1565913152966803694944706112976077379953431722850264445604405070862766366455 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1565913152966803694944706112976077379953431722850264445604405070862766366455 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (315110139453028290494804467878534070277282106051234807572133526790934276256 : Int) * 1565913152966803694944706112976077379953431722850264445604405070862766366455 = (315110139453028290494804467878534070277282106051234807572133526790934276256 : Int) * 1565913152966803694944706112976077379953431722850264445604405070862766366455 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH3)) = q11EdgeS005G014082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P05LogY ^ 2) 2 3 q11EdgeS005G014082P05LogH3 q11EdgeS005G014082P05LogH2 q11EdgeS005G014082P05LogH3_exact hBridge32
theorem q11EdgeS005G014082P05LogH1_exact : hsum (q11EdgeS005G014082P05LogY ^ 2) 1 5 = q11EdgeS005G014082P05LogH1 := by
  have hBridge1 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge8 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P05LogH1 = N3.frac (770203481049605198571291640574184819527418937580400843444944222155795264408620671036385838359878629) (2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895) := by simp only [q11EdgeS005G014082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P05LogH2 = N3.frac (315110139453028290494804467878534070277282106051234807572133526790934276256) (1565913152966803694944706112976077379953431722850264445604405070862766366455) := by simp only [q11EdgeS005G014082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1565913152966803694944706112976077379953431722850264445604405070862766366455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12564520869209836046569 : Int) * (315110139453028290494804467878534070277282106051234807572133526790934276256 : Int) * (2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 : Int) = (3959207923257195667065994801286623733500732977887167809707388224000924278580311880383472326965664 : Int) * 1467982317553070325057769 * 1565913152966803694944706112976077379953431722850264445604405070862766366455 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH2) = N3.frac (3959207923257195667065994801286623733500732977887167809707388224000924278580311880383472326965664) (2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 + (3959207923257195667065994801286623733500732977887167809707388224000924278580311880383472326965664 : Int) * 3) * (2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 : Int) = (770203481049605198571291640574184819527418937580400843444944222155795264408620671036385838359878629 : Int) * 3 * 2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH2)) = N3.frac (770203481049605198571291640574184819527418937580400843444944222155795264408620671036385838359878629) (2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (770203481049605198571291640574184819527418937580400843444944222155795264408620671036385838359878629 : Int) * 2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 = (770203481049605198571291640574184819527418937580400843444944222155795264408620671036385838359878629 : Int) * 2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH2)) = q11EdgeS005G014082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P05LogY ^ 2) 1 4 q11EdgeS005G014082P05LogH2 q11EdgeS005G014082P05LogH1 q11EdgeS005G014082P05LogH2_exact hBridge32
theorem q11EdgeS005G014082P05LogH0_exact : hsum (q11EdgeS005G014082P05LogY ^ 2) 0 6 = q11EdgeS005G014082P05LogH0 := by
  have hBridge1 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge8 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P05LogH0 = N3.frac (3384176369338538259785110355716018168834778038528190182800454725470826177305091122078302056768712188086794563997432954099156) (3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255) := by simp only [q11EdgeS005G014082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P05LogH1 = N3.frac (770203481049605198571291640574184819527418937580400843444944222155795264408620671036385838359878629) (2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895) := by simp only [q11EdgeS005G014082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12564520869209836046569 : Int) * (770203481049605198571291640574184819527418937580400843444944222155795264408620671036385838359878629 : Int) * (3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 : Int) = (9677237711185826995177013667726062352573259014624323103607697027384261963141378301417130719781402854649144199576031873901 : Int) * 1467982317553070325057769 * 2298732819379044008712676937318694587381754613807541026905710501795383020390121077468007098098738895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH1) = N3.frac (9677237711185826995177013667726062352573259014624323103607697027384261963141378301417130719781402854649144199576031873901) (3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 + (9677237711185826995177013667726062352573259014624323103607697027384261963141378301417130719781402854649144199576031873901 : Int) * 1) * (3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 : Int) = (3384176369338538259785110355716018168834778038528190182800454725470826177305091122078302056768712188086794563997432954099156 : Int) * 1 * 3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH1)) = N3.frac (3384176369338538259785110355716018168834778038528190182800454725470826177305091122078302056768712188086794563997432954099156) (3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3384176369338538259785110355716018168834778038528190182800454725470826177305091122078302056768712188086794563997432954099156 : Int) * 3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 = (3384176369338538259785110355716018168834778038528190182800454725470826177305091122078302056768712188086794563997432954099156 : Int) * 3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P05LogY ^ 2) * q11EdgeS005G014082P05LogH1)) = q11EdgeS005G014082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P05LogY ^ 2) 0 5 q11EdgeS005G014082P05LogH1 q11EdgeS005G014082P05LogH0 q11EdgeS005G014082P05LogH1_exact hBridge32
theorem q11EdgeS005G014082P05LogP0_exact : (q11EdgeS005G014082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P05LogP0 := by
  have hBridge1 : q11EdgeS005G014082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082P05LogP1_exact : (q11EdgeS005G014082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P05LogP1 := by
  have hBridge1 : q11EdgeS005G014082P05LogP1 = N3.frac (12564520869209836046569) (1467982317553070325057769) := by simp only [q11EdgeS005G014082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge10 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (12564520869209836046569 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1 * 1467982317553070325057769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P05LogP0 * (q11EdgeS005G014082P05LogY ^ 2)) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12564520869209836046569 : Int) * 1467982317553070325057769 = (12564520869209836046569 : Int) * 1467982317553070325057769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P05LogP0 * (q11EdgeS005G014082P05LogY ^ 2)) = q11EdgeS005G014082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P05LogY ^ 2) 0 q11EdgeS005G014082P05LogP0 q11EdgeS005G014082P05LogP1 q11EdgeS005G014082P05LogP0_exact hBridge19
theorem q11EdgeS005G014082P05LogP2_exact : (q11EdgeS005G014082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P05LogP2 := by
  have hBridge1 : q11EdgeS005G014082P05LogP2 = N3.frac (157867184672809493933413343863361707536671761) (2154972084648483403790380575401052264213187257361) := by simp only [q11EdgeS005G014082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P05LogP1 = N3.frac (12564520869209836046569) (1467982317553070325057769) := by simp only [q11EdgeS005G014082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge10 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge9.trans hBridge8
  have hInt11 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2154972084648483403790380575401052264213187257361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12564520869209836046569 : Int) * (12564520869209836046569 : Int) * (2154972084648483403790380575401052264213187257361 : Int) = (157867184672809493933413343863361707536671761 : Int) * 1467982317553070325057769 * 1467982317553070325057769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P05LogP1 * (q11EdgeS005G014082P05LogY ^ 2)) = N3.frac (157867184672809493933413343863361707536671761) (2154972084648483403790380575401052264213187257361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2154972084648483403790380575401052264213187257361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2154972084648483403790380575401052264213187257361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (157867184672809493933413343863361707536671761 : Int) * 2154972084648483403790380575401052264213187257361 = (157867184672809493933413343863361707536671761 : Int) * 2154972084648483403790380575401052264213187257361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P05LogP1 * (q11EdgeS005G014082P05LogY ^ 2)) = q11EdgeS005G014082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P05LogY ^ 2) 1 q11EdgeS005G014082P05LogP1 q11EdgeS005G014082P05LogP2 q11EdgeS005G014082P05LogP1_exact hBridge19
theorem q11EdgeS005G014082P05LogP3_exact : (q11EdgeS005G014082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P05LogP3 := by
  have hBridge1 : q11EdgeS005G014082P05LogP3 = N3.frac (1983525536384918049302421431371358304248025301523036722916463238009) (3163460915084451908979204268638540161522084288586392819402838526995487609) := by simp only [q11EdgeS005G014082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P05LogP2 = N3.frac (157867184672809493933413343863361707536671761) (2154972084648483403790380575401052264213187257361) := by simp only [q11EdgeS005G014082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge10 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge9.trans hBridge8
  have hInt11 : (2154972084648483403790380575401052264213187257361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3163460915084451908979204268638540161522084288586392819402838526995487609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (157867184672809493933413343863361707536671761 : Int) * (12564520869209836046569 : Int) * (3163460915084451908979204268638540161522084288586392819402838526995487609 : Int) = (1983525536384918049302421431371358304248025301523036722916463238009 : Int) * 2154972084648483403790380575401052264213187257361 * 1467982317553070325057769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P05LogP2 * (q11EdgeS005G014082P05LogY ^ 2)) = N3.frac (1983525536384918049302421431371358304248025301523036722916463238009) (3163460915084451908979204268638540161522084288586392819402838526995487609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3163460915084451908979204268638540161522084288586392819402838526995487609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3163460915084451908979204268638540161522084288586392819402838526995487609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1983525536384918049302421431371358304248025301523036722916463238009 : Int) * 3163460915084451908979204268638540161522084288586392819402838526995487609 = (1983525536384918049302421431371358304248025301523036722916463238009 : Int) * 3163460915084451908979204268638540161522084288586392819402838526995487609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P05LogP2 * (q11EdgeS005G014082P05LogY ^ 2)) = q11EdgeS005G014082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P05LogY ^ 2) 2 q11EdgeS005G014082P05LogP2 q11EdgeS005G014082P05LogP3 q11EdgeS005G014082P05LogP2_exact hBridge19
theorem q11EdgeS005G014082P05LogP4_exact : (q11EdgeS005G014082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P05LogP4 := by
  have hBridge1 : q11EdgeS005G014082P05LogP4 = N3.frac (24922047996518936804138711334400954244038469231689185897033951098051590639328633054841121) (4643904685614230320631670580441807247235867906681901064455980811707844485636608237309105248684321) := by simp only [q11EdgeS005G014082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P05LogP3 = N3.frac (1983525536384918049302421431371358304248025301523036722916463238009) (3163460915084451908979204268638540161522084288586392819402838526995487609) := by simp only [q11EdgeS005G014082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge10 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge9.trans hBridge8
  have hInt11 : (3163460915084451908979204268638540161522084288586392819402838526995487609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4643904685614230320631670580441807247235867906681901064455980811707844485636608237309105248684321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1983525536384918049302421431371358304248025301523036722916463238009 : Int) * (12564520869209836046569 : Int) * (4643904685614230320631670580441807247235867906681901064455980811707844485636608237309105248684321 : Int) = (24922047996518936804138711334400954244038469231689185897033951098051590639328633054841121 : Int) * 3163460915084451908979204268638540161522084288586392819402838526995487609 * 1467982317553070325057769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P05LogP3 * (q11EdgeS005G014082P05LogY ^ 2)) = N3.frac (24922047996518936804138711334400954244038469231689185897033951098051590639328633054841121) (4643904685614230320631670580441807247235867906681901064455980811707844485636608237309105248684321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4643904685614230320631670580441807247235867906681901064455980811707844485636608237309105248684321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4643904685614230320631670580441807247235867906681901064455980811707844485636608237309105248684321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24922047996518936804138711334400954244038469231689185897033951098051590639328633054841121 : Int) * 4643904685614230320631670580441807247235867906681901064455980811707844485636608237309105248684321 = (24922047996518936804138711334400954244038469231689185897033951098051590639328633054841121 : Int) * 4643904685614230320631670580441807247235867906681901064455980811707844485636608237309105248684321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P05LogP3 * (q11EdgeS005G014082P05LogY ^ 2)) = q11EdgeS005G014082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P05LogY ^ 2) 3 q11EdgeS005G014082P05LogP3 q11EdgeS005G014082P05LogP4 q11EdgeS005G014082P05LogP3_exact hBridge19
theorem q11EdgeS005G014082P05LogP5_exact : (q11EdgeS005G014082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P05LogP5 := by
  have hBridge1 : q11EdgeS005G014082P05LogP5 = N3.frac (313133592155711364853285404904971245876236472266843266745231769435418390028074484425353173812444903197052163849) (6817169962883540268262491600097559811075161170734476484236054602916044273418080290458353385957435929761909938985569539849) := by simp only [q11EdgeS005G014082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P05LogP4 = N3.frac (24922047996518936804138711334400954244038469231689185897033951098051590639328633054841121) (4643904685614230320631670580441807247235867906681901064455980811707844485636608237309105248684321) := by simp only [q11EdgeS005G014082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge10 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge9.trans hBridge8
  have hInt11 : (4643904685614230320631670580441807247235867906681901064455980811707844485636608237309105248684321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6817169962883540268262491600097559811075161170734476484236054602916044273418080290458353385957435929761909938985569539849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24922047996518936804138711334400954244038469231689185897033951098051590639328633054841121 : Int) * (12564520869209836046569 : Int) * (6817169962883540268262491600097559811075161170734476484236054602916044273418080290458353385957435929761909938985569539849 : Int) = (313133592155711364853285404904971245876236472266843266745231769435418390028074484425353173812444903197052163849 : Int) * 4643904685614230320631670580441807247235867906681901064455980811707844485636608237309105248684321 * 1467982317553070325057769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P05LogP4 * (q11EdgeS005G014082P05LogY ^ 2)) = N3.frac (313133592155711364853285404904971245876236472266843266745231769435418390028074484425353173812444903197052163849) (6817169962883540268262491600097559811075161170734476484236054602916044273418080290458353385957435929761909938985569539849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6817169962883540268262491600097559811075161170734476484236054602916044273418080290458353385957435929761909938985569539849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6817169962883540268262491600097559811075161170734476484236054602916044273418080290458353385957435929761909938985569539849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (313133592155711364853285404904971245876236472266843266745231769435418390028074484425353173812444903197052163849 : Int) * 6817169962883540268262491600097559811075161170734476484236054602916044273418080290458353385957435929761909938985569539849 = (313133592155711364853285404904971245876236472266843266745231769435418390028074484425353173812444903197052163849 : Int) * 6817169962883540268262491600097559811075161170734476484236054602916044273418080290458353385957435929761909938985569539849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P05LogP4 * (q11EdgeS005G014082P05LogY ^ 2)) = q11EdgeS005G014082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P05LogY ^ 2) 4 q11EdgeS005G014082P05LogP4 q11EdgeS005G014082P05LogP5 q11EdgeS005G014082P05LogP4_exact hBridge19
theorem q11EdgeS005G014082P05LogP6_exact : (q11EdgeS005G014082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P05LogP6 := by
  have hBridge1 : q11EdgeS005G014082P05LogP6 = N3.frac (3934373553491076856265481696196302726733190914344983867377639874028487251884072079576695467793127351916426871941371199617940982284081) (10007484961266957851512832628208595929841180670227543301962355794440661696937210206848670084273577045986755953170836821474053741112644247672536881) := by simp only [q11EdgeS005G014082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P05LogP5 = N3.frac (313133592155711364853285404904971245876236472266843266745231769435418390028074484425353173812444903197052163849) (6817169962883540268262491600097559811075161170734476484236054602916044273418080290458353385957435929761909938985569539849) := by simp only [q11EdgeS005G014082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge10 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge9.trans hBridge8
  have hInt11 : (6817169962883540268262491600097559811075161170734476484236054602916044273418080290458353385957435929761909938985569539849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10007484961266957851512832628208595929841180670227543301962355794440661696937210206848670084273577045986755953170836821474053741112644247672536881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (313133592155711364853285404904971245876236472266843266745231769435418390028074484425353173812444903197052163849 : Int) * (12564520869209836046569 : Int) * (10007484961266957851512832628208595929841180670227543301962355794440661696937210206848670084273577045986755953170836821474053741112644247672536881 : Int) = (3934373553491076856265481696196302726733190914344983867377639874028487251884072079576695467793127351916426871941371199617940982284081 : Int) * 6817169962883540268262491600097559811075161170734476484236054602916044273418080290458353385957435929761909938985569539849 * 1467982317553070325057769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P05LogP5 * (q11EdgeS005G014082P05LogY ^ 2)) = N3.frac (3934373553491076856265481696196302726733190914344983867377639874028487251884072079576695467793127351916426871941371199617940982284081) (10007484961266957851512832628208595929841180670227543301962355794440661696937210206848670084273577045986755953170836821474053741112644247672536881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10007484961266957851512832628208595929841180670227543301962355794440661696937210206848670084273577045986755953170836821474053741112644247672536881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10007484961266957851512832628208595929841180670227543301962355794440661696937210206848670084273577045986755953170836821474053741112644247672536881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3934373553491076856265481696196302726733190914344983867377639874028487251884072079576695467793127351916426871941371199617940982284081 : Int) * 10007484961266957851512832628208595929841180670227543301962355794440661696937210206848670084273577045986755953170836821474053741112644247672536881 = (3934373553491076856265481696196302726733190914344983867377639874028487251884072079576695467793127351916426871941371199617940982284081 : Int) * 10007484961266957851512832628208595929841180670227543301962355794440661696937210206848670084273577045986755953170836821474053741112644247672536881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P05LogP5 * (q11EdgeS005G014082P05LogY ^ 2)) = q11EdgeS005G014082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P05LogY ^ 2) 5 q11EdgeS005G014082P05LogP5 q11EdgeS005G014082P05LogP6 q11EdgeS005G014082P05LogP5_exact hBridge19
def q11EdgeS005G014082P05LogPositive : QI := ⟨((51006562103 : Rat) / 274877906944), ((102013124207 : Rat) / 549755813888)⟩
theorem q11EdgeS005G014082P05LogPositive_exact : logPos q11EdgeS005G014082P05LogArgument q11EdgeS005G014082P05LogK = q11EdgeS005G014082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082P05LogArgument q11EdgeS005G014082P05LogK q11EdgeS005G014082P05LogDown q11EdgeS005G014082P05LogUp q11EdgeS005G014082P05LogY q11EdgeS005G014082P05LogH0 q11EdgeS005G014082P05LogP6 q11EdgeS005G014082P05LogPositive
    q11EdgeS005G014082P05LogDown_exact q11EdgeS005G014082P05LogUp_exact q11EdgeS005G014082P05LogY_exact q11EdgeS005G014082P05LogH0_exact q11EdgeS005G014082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P05LogDown = N3.frac (661847387475) (549755813888) := by simp only [q11EdgeS005G014082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P05LogUp = N3.frac (1323694774951) (1099511627776) := by simp only [q11EdgeS005G014082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P05LogY = N3.frac (112091573587) (1211603201363) := by simp only [q11EdgeS005G014082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082P05LogH0 = N3.frac (3384176369338538259785110355716018168834778038528190182800454725470826177305091122078302056768712188086794563997432954099156) (3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255) := by simp only [q11EdgeS005G014082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P05LogP6 = N3.frac (3934373553491076856265481696196302726733190914344983867377639874028487251884072079576695467793127351916426871941371199617940982284081) (10007484961266957851512832628208595929841180670227543301962355794440661696937210206848670084273577045986755953170836821474053741112644247672536881) := by simp only [q11EdgeS005G014082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (661847387475 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1211603201363 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1211603201363 ≤ (112091573587 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G014082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (112091573587 : Int) * (3384176369338538259785110355716018168834778038528190182800454725470826177305091122078302056768712188086794563997432954099156 : Int) * (4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565 : Int) = (379337654535097251861717620244657796646572512550494151049308152597174995675079530860180395372303553670154717613269836853504338068592572 : Int) * 1211603201363 * 3374499131627352432789933342048292106482204779513565859696847028443441915341949743776884926048930785232145419797856922225255 := by decide +kernel
  have hBridge21 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogH0) = N3.frac (379337654535097251861717620244657796646572512550494151049308152597174995675079530860180395372303553670154717613269836853504338068592572) (4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (379337654535097251861717620244657796646572512550494151049308152597174995675079530860180395372303553670154717613269836853504338068592572 : Int) * (4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565 : Int) = (758675309070194503723435240489315593293145025100988302098616305194349991350159061720360790744607107340309435226539673707008676137185144 : Int) * 1 * 4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogH0)) = N3.frac (758675309070194503723435240489315593293145025100988302098616305194349991350159061720360790744607107340309435226539673707008676137185144) (4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (10007484961266957851512832628208595929841180670227543301962355794440661696937210206848670084273577045986755953170836821474053741112644247672536881 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (12125100816663124189364936405013935968350866244199365446316298080657538869949175978615928101784872949228986184160784403747642817373186580078172346715286968803 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (112091573587 : Int) * (3934373553491076856265481696196302726733190914344983867377639874028487251884072079576695467793127351916426871941371199617940982284081 : Int) * (12125100816663124189364936405013935968350866244199365446316298080657538869949175978615928101784872949228986184160784403747642817373186580078172346715286968803 : Int) = (441010122689891722181954863557189445090942221490620573074488568658049588928854869901083279838422723060202608190320435371656897901119128750168547 : Int) * 1211603201363 * 10007484961266957851512832628208595929841180670227543301962355794440661696937210206848670084273577045986755953170836821474053741112644247672536881 := by decide +kernel
  have hBridge31 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogP6) = N3.frac (441010122689891722181954863557189445090942221490620573074488568658049588928854869901083279838422723060202608190320435371656897901119128750168547) (12125100816663124189364936405013935968350866244199365446316298080657538869949175978615928101784872949228986184160784403747642817373186580078172346715286968803) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1211603201363 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (112091573587 : Int) * (112091573587 : Int) * (1467982317553070325057769 : Int) = (12564520869209836046569 : Int) * 1211603201363 * 1211603201363 := by decide +kernel
  have hBridge36 : (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) = N3.frac (12564520869209836046569) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G014082P05LogY ^ 2) = (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogY) := pow_two q11EdgeS005G014082P05LogY
  have hBridge38 : (q11EdgeS005G014082P05LogY ^ 2) = N3.frac (12564520869209836046569) (1467982317553070325057769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1467982317553070325057769 - (12564520869209836046569 : Int) * 1) * (1467982317553070325057769 : Int) = (1455417796683860489011200 : Int) * 1 * 1467982317553070325057769 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G014082P05LogY ^ 2)) = N3.frac (1455417796683860489011200) (1467982317553070325057769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (12125100816663124189364936405013935968350866244199365446316298080657538869949175978615928101784872949228986184160784403747642817373186580078172346715286968803 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1467982317553070325057769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (12021321581429434494535533251196807117975260408127536915264137844025863250023502409293032175117398450060981698061050812924826993694920540721208693793121894400 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1455417796683860489011200 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (441010122689891722181954863557189445090942221490620573074488568658049588928854869901083279838422723060202608190320435371656897901119128750168547 : Int) * 1467982317553070325057769 * (12021321581429434494535533251196807117975260408127536915264137844025863250023502409293032175117398450060981698061050812924826993694920540721208693793121894400 : Int) = (441010122689891722181954863557189445090942221490620573074488568658049588928854869901083279838422723060202608190320435371656897901119128750168547 : Int) * 12125100816663124189364936405013935968350866244199365446316298080657538869949175978615928101784872949228986184160784403747642817373186580078172346715286968803 * (1455417796683860489011200 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogP6) / ((1 : Rat) - (q11EdgeS005G014082P05LogY ^ 2))) = N3.frac (441010122689891722181954863557189445090942221490620573074488568658049588928854869901083279838422723060202608190320435371656897901119128750168547) (12021321581429434494535533251196807117975260408127536915264137844025863250023502409293032175117398450060981698061050812924826993694920540721208693793121894400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12021321581429434494535533251196807117975260408127536915264137844025863250023502409293032175117398450060981698061050812924826993694920540721208693793121894400 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6010660790714717247267766625598403558987630204063768457632068922012931625011751204646516087558699225030490849030525406462413496847460270360604346896560947200 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (441010122689891722181954863557189445090942221490620573074488568658049588928854869901083279838422723060202608190320435371656897901119128750168547 : Int) * (6010660790714717247267766625598403558987630204063768457632068922012931625011751204646516087558699225030490849030525406462413496847460270360604346896560947200 : Int) = (441010122689891722181954863557189445090942221490620573074488568658049588928854869901083279838422723060202608190320435371656897901119128750168547 : Int) * 1 * 12021321581429434494535533251196807117975260408127536915264137844025863250023502409293032175117398450060981698061050812924826993694920540721208693793121894400 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogP6) / ((1 : Rat) - (q11EdgeS005G014082P05LogY ^ 2)))) = N3.frac (441010122689891722181954863557189445090942221490620573074488568658049588928854869901083279838422723060202608190320435371656897901119128750168547) (6010660790714717247267766625598403558987630204063768457632068922012931625011751204646516087558699225030490849030525406462413496847460270360604346896560947200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G014082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G014082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G014082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G014082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1323694774951 : Int) * 549755813888 - (661847387475 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G014082P05LogUp - q11EdgeS005G014082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1323694774950 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (661847387475 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1323694774950 : Int) = (1 : Int) * 1099511627776 * (661847387475 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G014082P05LogUp - q11EdgeS005G014082P05LogDown) / q11EdgeS005G014082P05LogDown) = N3.frac (1) (1323694774950) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (6010660790714717247267766625598403558987630204063768457632068922012931625011751204646516087558699225030490849030525406462413496847460270360604346896560947200 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((758675309070194503723435240489315593293145025100988302098616305194349991350159061720360790744607107340309435226539673707008676137185144 : Int) * 6010660790714717247267766625598403558987630204063768457632068922012931625011751204646516087558699225030490849030525406462413496847460270360604346896560947200 - (441010122689891722181954863557189445090942221490620573074488568658049588928854869901083279838422723060202608190320435371656897901119128750168547 : Int) * 4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565) * (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) = (36806318224165092058015981018657881659559277746282021704041232070861700468586067483515939004937336523681009102484821047288400421971816531047902563154974091709 : Int) * 4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565 * 6010660790714717247267766625598403558987630204063768457632068922012931625011751204646516087558699225030490849030525406462413496847460270360604346896560947200 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogP6) / ((1 : Rat) - (q11EdgeS005G014082P05LogY ^ 2))))) = N3.frac (36806318224165092058015981018657881659559277746282021704041232070861700468586067483515939004937336523681009102484821047288400421971816531047902563154974091709) (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G014082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((36806318224165092058015981018657881659559277746282021704041232070861700468586067483515939004937336523681009102484821047288400421971816531047902563154974091709 : Int) * 1 + (0 : Int) * 198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600) * (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) = (36806318224165092058015981018657881659559277746282021704041232070861700468586067483515939004937336523681009102484821047288400421971816531047902563154974091709 : Int) * 198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogP6) / ((1 : Rat) - (q11EdgeS005G014082P05LogY ^ 2))))) + ((q11EdgeS005G014082P05LogK : Rat) * L2.lo)) = N3.frac (36806318224165092058015981018657881659559277746282021704041232070861700468586067483515939004937336523681009102484821047288400421971816531047902563154974091709) (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (6010660790714717247267766625598403558987630204063768457632068922012931625011751204646516087558699225030490849030525406462413496847460270360604346896560947200 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((758675309070194503723435240489315593293145025100988302098616305194349991350159061720360790744607107340309435226539673707008676137185144 : Int) * 6010660790714717247267766625598403558987630204063768457632068922012931625011751204646516087558699225030490849030525406462413496847460270360604346896560947200 + (441010122689891722181954863557189445090942221490620573074488568658049588928854869901083279838422723060202608190320435371656897901119128750168547 : Int) * 4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565) * (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) = (36806318224194198726113513872321890680554052249658023890659613028684616714117498756385243426350808020150345002206794419428961570706345886309376425652485215811 : Int) * 4088553950876363731504149530905084415960402195049175953496441156339367743410846734410331363200542050170472793763841007294749063809022565 * 6010660790714717247267766625598403558987630204063768457632068922012931625011751204646516087558699225030490849030525406462413496847460270360604346896560947200 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogP6) / ((1 : Rat) - (q11EdgeS005G014082P05LogY ^ 2))))) = N3.frac (36806318224194198726113513872321890680554052249658023890659613028684616714117498756385243426350808020150345002206794419428961570706345886309376425652485215811) (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1323694774950 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((36806318224194198726113513872321890680554052249658023890659613028684616714117498756385243426350808020150345002206794419428961570706345886309376425652485215811 : Int) * 1323694774950 + (1 : Int) * 198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600) * (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) = (36806318224344045813106116093260223242674850789149600960387551792051160343931822020686187692727006599772484104030410179421055009628369520754913442027107374659 : Int) * 198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 * 1323694774950 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogP6) / ((1 : Rat) - (q11EdgeS005G014082P05LogY ^ 2))))) + ((q11EdgeS005G014082P05LogUp - q11EdgeS005G014082P05LogDown) / q11EdgeS005G014082P05LogDown)) = N3.frac (36806318224344045813106116093260223242674850789149600960387551792051160343931822020686187692727006599772484104030410179421055009628369520754913442027107374659) (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G014082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((36806318224344045813106116093260223242674850789149600960387551792051160343931822020686187692727006599772484104030410179421055009628369520754913442027107374659 : Int) * 1 + (0 : Int) * 198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600) * (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Int) = (36806318224344045813106116093260223242674850789149600960387551792051160343931822020686187692727006599772484104030410179421055009628369520754913442027107374659 : Int) * 198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogP6) / ((1 : Rat) - (q11EdgeS005G014082P05LogY ^ 2))))) + ((q11EdgeS005G014082P05LogUp - q11EdgeS005G014082P05LogDown) / q11EdgeS005G014082P05LogDown)) + ((q11EdgeS005G014082P05LogK : Rat) * L2.hi)) = N3.frac (36806318224344045813106116093260223242674850789149600960387551792051160343931822020686187692727006599772484104030410179421055009628369520754913442027107374659) (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Nat) := by decide +kernel
  have hInt113 : (204026248412 : Int) * 198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 ≤ (36806318224165092058015981018657881659559277746282021704041232070861700468586067483515939004937336523681009102484821047288400421971816531047902563154974091709 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (36806318224165092058015981018657881659559277746282021704041232070861700468586067483515939004937336523681009102484821047288400421971816531047902563154974091709 : Int) * 1099511627776 < ((204026248412 : Int)+1) * 198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogP6) / ((1 : Rat) - (q11EdgeS005G014082P05LogY ^ 2))))) + ((q11EdgeS005G014082P05LogK : Rat) * L2.lo))) = N3.frac (204026248412) 1099511627776 := root129_rdn_cert (204026248412 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 : Nat) := by decide +kernel
  have hInt117 : ((204026248414 : Int)-1) * 198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 < (36806318224344045813106116093260223242674850789149600960387551792051160343931822020686187692727006599772484104030410179421055009628369520754913442027107374659 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (36806318224344045813106116093260223242674850789149600960387551792051160343931822020686187692727006599772484104030410179421055009628369520754913442027107374659 : Int) * 1099511627776 ≤ (204026248414 : Int) * 198351806093585669159836298644747317446591796734104359101858274426426743625387789753335030889437074426006198018007338413259645395966188921899943447586511257600 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogP6) / ((1 : Rat) - (q11EdgeS005G014082P05LogY ^ 2))))) + ((q11EdgeS005G014082P05LogUp - q11EdgeS005G014082P05LogDown) / q11EdgeS005G014082P05LogDown)) + ((q11EdgeS005G014082P05LogK : Rat) * L2.hi))) = N3.frac (204026248414) 1099511627776 := root129_rup_cert (204026248414 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G014082P05LogPositive.lo = N3.frac (51006562103) (274877906944) := by simp only [q11EdgeS005G014082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G014082P05LogPositive.hi = N3.frac (102013124207) (549755813888) := by simp only [q11EdgeS005G014082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (204026248412 : Int) * 274877906944 = (51006562103 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogP6) / ((1 : Rat) - (q11EdgeS005G014082P05LogY ^ 2))))) + ((q11EdgeS005G014082P05LogK : Rat) * L2.lo))) = q11EdgeS005G014082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (204026248414 : Int) * 549755813888 = (102013124207 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P05LogY * q11EdgeS005G014082P05LogP6) / ((1 : Rat) - (q11EdgeS005G014082P05LogY ^ 2))))) + ((q11EdgeS005G014082P05LogUp - q11EdgeS005G014082P05LogDown) / q11EdgeS005G014082P05LogDown)) + ((q11EdgeS005G014082P05LogK : Rat) * L2.hi))) = q11EdgeS005G014082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G014082P05LogValue : QI := ⟨((51006562103 : Rat) / 274877906944), ((102013124207 : Rat) / 549755813888)⟩
theorem q11EdgeS005G014082P05LogValue_exact : logI q11EdgeS005G014082P05LogArgument = q11EdgeS005G014082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082P05LogArgument q11EdgeS005G014082P05LogK q11EdgeS005G014082P05LogPositive q11EdgeS005G014082P05LogValue q11EdgeS005G014082P05LogK_exact q11EdgeS005G014082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P05LogArgument = N3.frac (15599726419165976364396692780086085288969) (12957730824799791598001104968000006250000) := by simp only [q11EdgeS005G014082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12957730824799791598001104968000006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12957730824799791598001104968000006250000 < (15599726419165976364396692780086085288969 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P05LogPositive.lo = N3.frac (51006562103) (274877906944) := by simp only [q11EdgeS005G014082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082P05LogPositive.hi = N3.frac (102013124207) (549755813888) := by simp only [q11EdgeS005G014082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082P05LogValue.lo = N3.frac (51006562103) (274877906944) := by simp only [q11EdgeS005G014082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082P05LogValue.hi = N3.frac (102013124207) (549755813888) := by simp only [q11EdgeS005G014082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (51006562103 : Int) * 274877906944 = (51006562103 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082P05LogPositive.lo = q11EdgeS005G014082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (102013124207 : Int) * 549755813888 = (102013124207 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082P05LogPositive.hi = q11EdgeS005G014082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082P05AtanMagnitude : Rat := ((16833408624238722563 : Rat) / 123759293684375000000)
def q11EdgeS005G014082P05AtanReduced : Rat := ((16833408624238722563 : Rat) / 123759293684375000000)
def q11EdgeS005G014082P05AtanRatio : Rat := ((-56425659187420109748 : Rat) / 511870583361738722563)
def q11EdgeS005G014082P05AtanDown : Rat := ((-121203816743 : Rat) / 1099511627776)
def q11EdgeS005G014082P05AtanUp : Rat := ((-60601908371 : Rat) / 549755813888)
def q11EdgeS005G014082P05AtanIndex : Nat := 1
theorem q11EdgeS005G014082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082P05AtanArgument = q11EdgeS005G014082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082P05AtanArgument = N3.frac (-16833408624238722563) (123759293684375000000) := by simp only [q11EdgeS005G014082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (123759293684375000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-16833408624238722563 : Int) * 1 < (0 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G014082P05AtanArgument) = N3.frac (16833408624238722563) (123759293684375000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-16833408624238722563) (123759293684375000000))
  have hBridge8 : q11EdgeS005G014082P05AtanMagnitude = N3.frac (16833408624238722563) (123759293684375000000) := by simp only [q11EdgeS005G014082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16833408624238722563 : Int) * 123759293684375000000 = (16833408624238722563 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G014082P05AtanArgument) = q11EdgeS005G014082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G014082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082P05AtanMagnitude = q11EdgeS005G014082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G014082P05AtanMagnitude = N3.frac (16833408624238722563) (123759293684375000000) := by simp only [q11EdgeS005G014082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (123759293684375000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (16833408624238722563 : Int) * 1 ≤ (1 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P05AtanReduced = N3.frac (16833408624238722563) (123759293684375000000) := by simp only [q11EdgeS005G014082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16833408624238722563 : Int) * 123759293684375000000 = (16833408624238722563 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P05AtanMagnitude = q11EdgeS005G014082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P05AtanIndex_exact : atIdx q11EdgeS005G014082P05AtanReduced = q11EdgeS005G014082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G014082P05AtanReduced = N3.frac (16833408624238722563) (123759293684375000000) := by simp only [q11EdgeS005G014082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 123759293684375000000 ≤ (16833408624238722563 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (16833408624238722563 : Int) * 8 < (3 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G014082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G014082P05AtanIndex]
theorem q11EdgeS005G014082P05AtanRatio_exact : (q11EdgeS005G014082P05AtanReduced - (q11EdgeS005G014082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082P05AtanReduced * ((q11EdgeS005G014082P05AtanIndex : Rat) / 4)) = q11EdgeS005G014082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G014082P05AtanReduced = N3.frac (16833408624238722563) (123759293684375000000) := by simp only [q11EdgeS005G014082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G014082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G014082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G014082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((16833408624238722563 : Int) * 4 - (1 : Int) * 123759293684375000000) * (123759293684375000000 : Int) = (-14106414796855027437 : Int) * 123759293684375000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082P05AtanReduced - ((q11EdgeS005G014082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-14106414796855027437) (123759293684375000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16833408624238722563 : Int) * (1 : Int) * (495037174737500000000 : Int) = (16833408624238722563 : Int) * 123759293684375000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P05AtanReduced * ((q11EdgeS005G014082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (16833408624238722563) (495037174737500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 495037174737500000000 + (16833408624238722563 : Int) * 1) * (495037174737500000000 : Int) = (511870583361738722563 : Int) * 1 * 495037174737500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082P05AtanReduced * ((q11EdgeS005G014082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (511870583361738722563) (495037174737500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (511870583361738722563 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (511870583361738722563 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-14106414796855027437 : Int) * 495037174737500000000 * (511870583361738722563 : Int) = (-56425659187420109748 : Int) * 123759293684375000000 * (511870583361738722563 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082P05AtanReduced - ((q11EdgeS005G014082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P05AtanReduced * ((q11EdgeS005G014082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-56425659187420109748) (511870583361738722563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082P05AtanRatio = N3.frac (-56425659187420109748) (511870583361738722563) := by simp only [q11EdgeS005G014082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (511870583361738722563 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (511870583361738722563 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-56425659187420109748 : Int) * 511870583361738722563 = (-56425659187420109748 : Int) * 511870583361738722563 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082P05AtanReduced - ((q11EdgeS005G014082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P05AtanReduced * ((q11EdgeS005G014082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082P05AtanDown_exact : rdn q11EdgeS005G014082P05AtanRatio = q11EdgeS005G014082P05AtanDown := by
  have hBridge1 : q11EdgeS005G014082P05AtanRatio = N3.frac (-56425659187420109748) (511870583361738722563) := by simp only [q11EdgeS005G014082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (511870583361738722563 : Nat) := by decide +kernel
  have hInt3 : (-121203816743 : Int) * 511870583361738722563 ≤ (-56425659187420109748 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-56425659187420109748 : Int) * 1099511627776 < ((-121203816743 : Int)+1) * 511870583361738722563 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082P05AtanRatio) = N3.frac (-121203816743) 1099511627776 := root129_rdn_cert (-121203816743 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-121203816743 : Int) * 1099511627776 = (-121203816743 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082P05AtanRatio) = q11EdgeS005G014082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082P05AtanUp_exact : rup q11EdgeS005G014082P05AtanRatio = q11EdgeS005G014082P05AtanUp := by
  have hBridge1 : q11EdgeS005G014082P05AtanRatio = N3.frac (-56425659187420109748) (511870583361738722563) := by simp only [q11EdgeS005G014082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (511870583361738722563 : Nat) := by decide +kernel
  have hInt3 : ((-121203816742 : Int)-1) * 511870583361738722563 < (-56425659187420109748 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-56425659187420109748 : Int) * 1099511627776 ≤ (-121203816742 : Int) * 511870583361738722563 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082P05AtanRatio) = N3.frac (-121203816742) 1099511627776 := root129_rup_cert (-121203816742 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P05AtanUp = N3.frac (-60601908371) (549755813888) := by simp only [q11EdgeS005G014082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-121203816742 : Int) * 549755813888 = (-60601908371 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082P05AtanRatio) = q11EdgeS005G014082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082P05AtanH0 : Rat := ((8911515708600000165367194967698930297209209551585131788272854330464904284169134963013725967448465171742058325555054282356533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G014082P05AtanH1 : Rat := ((2449232438966833696346788393104601566254065312704313412145266928577185284230599648171551454871454843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G014082P05AtanH2 : Rat := ((1213896815188016638979929365762476456569131976701392569596495570290349184213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G014082P05AtanH3 : Rat := ((143334771668844967121129067976309613134248261119839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G014082P05AtanH4 : Rat := ((13165970729023284377615495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G014082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P05AtanP1 : Rat := ((14690365193070727128049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G014082P05AtanP2 : Rat := ((215806829505783941929188769523556059642546401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G014082P05AtanP3 : Rat := ((3170281136598717209959192262782300846349880969289988653471951101649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G014082P05AtanP4 : Rat := ((46572587661338498589534137700009945498907146339921380343900170329570342277253195438052801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G014082P05AtanP5 : Rat := ((684168320731362296841668655989970565959337963894813109089290233224467353837829130040593300520297176103550115249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G014082P05AtanP6 : Rat := ((10050682485073654249422819418493086006574601457202200307705076556769049406883851995324510831492925740781614573482857019941704730519201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G014082P05AtanH6_exact : hsum (-q11EdgeS005G014082P05AtanDown ^ 2) 6 0 = q11EdgeS005G014082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge8 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (-14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082P05AtanH5_exact : hsum (-q11EdgeS005G014082P05AtanDown ^ 2) 5 1 = q11EdgeS005G014082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge8 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (-14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-14690365193070727128049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH6)) = q11EdgeS005G014082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P05AtanDown ^ 2) 5 0 q11EdgeS005G014082P05AtanH6 q11EdgeS005G014082P05AtanH5 q11EdgeS005G014082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8c3a4ee5404c8f06 : q11EdgeS005G014082P05AtanH4 = N3.frac (13165970729023284377615495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanH4_exact : hsum (-q11EdgeS005G014082P05AtanDown ^ 2) 4 2 = q11EdgeS005G014082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge8 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (-14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P05AtanH4 = N3.frac (13165970729023284377615495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c3a4ee5404c8f06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14690365193070727128049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14690365193070727128049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH5) = N3.frac (-14690365193070727128049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14690365193070727128049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13165970729023284377615495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH5)) = N3.frac (13165970729023284377615495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13165970729023284377615495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13165970729023284377615495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH5)) = q11EdgeS005G014082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P05AtanDown ^ 2) 4 1 q11EdgeS005G014082P05AtanH5 q11EdgeS005G014082P05AtanH4 q11EdgeS005G014082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e636d84de4c92887 : q11EdgeS005G014082P05AtanH3 = N3.frac (143334771668844967121129067976309613134248261119839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanH3_exact : hsum (-q11EdgeS005G014082P05AtanDown ^ 2) 3 3 = q11EdgeS005G014082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge8 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (-14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P05AtanH3 = N3.frac (143334771668844967121129067976309613134248261119839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e636d84de4c92887
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P05AtanH4 = N3.frac (13165970729023284377615495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c3a4ee5404c8f06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14690365193070727128049 : Int) * (13165970729023284377615495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-193412918130631683005104351800343687384151519255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH4) = N3.frac (-193412918130631683005104351800343687384151519255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-193412918130631683005104351800343687384151519255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143334771668844967121129067976309613134248261119839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH4)) = N3.frac (143334771668844967121129067976309613134248261119839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143334771668844967121129067976309613134248261119839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143334771668844967121129067976309613134248261119839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH4)) = q11EdgeS005G014082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P05AtanDown ^ 2) 3 2 q11EdgeS005G014082P05AtanH4 q11EdgeS005G014082P05AtanH3 q11EdgeS005G014082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_43e32010c381ed46 : q11EdgeS005G014082P05AtanH2 = N3.frac (1213896815188016638979929365762476456569131976701392569596495570290349184213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanH2_exact : hsum (-q11EdgeS005G014082P05AtanDown ^ 2) 2 4 = q11EdgeS005G014082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge8 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (-14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P05AtanH2 = N3.frac (1213896815188016638979929365762476456569131976701392569596495570290349184213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_43e32010c381ed46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P05AtanH3 = N3.frac (143334771668844967121129067976309613134248261119839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e636d84de4c92887
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14690365193070727128049 : Int) * (143334771668844967121129067976309613134248261119839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2105640140680740284259160450473214979862872766682273676355505441087264111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH3) = N3.frac (-2105640140680740284259160450473214979862872766682273676355505441087264111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2105640140680740284259160450473214979862872766682273676355505441087264111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213896815188016638979929365762476456569131976701392569596495570290349184213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH3)) = N3.frac (1213896815188016638979929365762476456569131976701392569596495570290349184213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213896815188016638979929365762476456569131976701392569596495570290349184213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213896815188016638979929365762476456569131976701392569596495570290349184213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH3)) = q11EdgeS005G014082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P05AtanDown ^ 2) 2 3 q11EdgeS005G014082P05AtanH3 q11EdgeS005G014082P05AtanH2 q11EdgeS005G014082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34e944b46e3e03d6 : q11EdgeS005G014082P05AtanH1 = N3.frac (2449232438966833696346788393104601566254065312704313412145266928577185284230599648171551454871454843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanH1_exact : hsum (-q11EdgeS005G014082P05AtanDown ^ 2) 1 5 = q11EdgeS005G014082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge8 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (-14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P05AtanH1 = N3.frac (2449232438966833696346788393104601566254065312704313412145266928577185284230599648171551454871454843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34e944b46e3e03d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P05AtanH2 = N3.frac (1213896815188016638979929365762476456569131976701392569596495570290349184213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_43e32010c381ed46
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14690365193070727128049 : Int) * (1213896815188016638979929365762476456569131976701392569596495570290349184213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17832587521817448819461677521231126112058410617620537143566128457478499046040187104969755540290437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH2) = N3.frac (-17832587521817448819461677521231126112058410617620537143566128457478499046040187104969755540290437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17832587521817448819461677521231126112058410617620537143566128457478499046040187104969755540290437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449232438966833696346788393104601566254065312704313412145266928577185284230599648171551454871454843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH2)) = N3.frac (2449232438966833696346788393104601566254065312704313412145266928577185284230599648171551454871454843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449232438966833696346788393104601566254065312704313412145266928577185284230599648171551454871454843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449232438966833696346788393104601566254065312704313412145266928577185284230599648171551454871454843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH2)) = q11EdgeS005G014082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P05AtanDown ^ 2) 1 4 q11EdgeS005G014082P05AtanH2 q11EdgeS005G014082P05AtanH1 q11EdgeS005G014082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7de15c9f22bb889e : q11EdgeS005G014082P05AtanH0 = N3.frac (8911515708600000165367194967698930297209209551585131788272854330464904284169134963013725967448465171742058325555054282356533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanH0_exact : hsum (-q11EdgeS005G014082P05AtanDown ^ 2) 0 6 = q11EdgeS005G014082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge8 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (-14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P05AtanH0 = N3.frac (8911515708600000165367194967698930297209209551585131788272854330464904284169134963013725967448465171742058325555054282356533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7de15c9f22bb889e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P05AtanH1 = N3.frac (2449232438966833696346788393104601566254065312704313412145266928577185284230599648171551454871454843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34e944b46e3e03d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14690365193070727128049 : Int) * (2449232438966833696346788393104601566254065312704313412145266928577185284230599648171551454871454843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35980118971138097790564963291505847343221020568127683685380339948439726119219776377995181667212414183346165330515782191307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH1) = N3.frac (-35980118971138097790564963291505847343221020568127683685380339948439726119219776377995181667212414183346165330515782191307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35980118971138097790564963291505847343221020568127683685380339948439726119219776377995181667212414183346165330515782191307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911515708600000165367194967698930297209209551585131788272854330464904284169134963013725967448465171742058325555054282356533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH1)) = N3.frac (8911515708600000165367194967698930297209209551585131788272854330464904284169134963013725967448465171742058325555054282356533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911515708600000165367194967698930297209209551585131788272854330464904284169134963013725967448465171742058325555054282356533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911515708600000165367194967698930297209209551585131788272854330464904284169134963013725967448465171742058325555054282356533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P05AtanDown ^ 2)) * q11EdgeS005G014082P05AtanH1)) = q11EdgeS005G014082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P05AtanDown ^ 2) 0 5 q11EdgeS005G014082P05AtanH1 q11EdgeS005G014082P05AtanH0 q11EdgeS005G014082P05AtanH1_exact hBridge33
theorem q11EdgeS005G014082P05AtanP0_exact : (q11EdgeS005G014082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G014082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0aa7f801ba6a3b51 : q11EdgeS005G014082P05AtanP1 = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanP1_exact : (q11EdgeS005G014082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G014082P05AtanP1 = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0aa7f801ba6a3b51
  have hBridge2 : q11EdgeS005G014082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge10 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14690365193070727128049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P05AtanP0 * (q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14690365193070727128049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14690365193070727128049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P05AtanP0 * (q11EdgeS005G014082P05AtanDown ^ 2)) = q11EdgeS005G014082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P05AtanDown ^ 2) 0 q11EdgeS005G014082P05AtanP0 q11EdgeS005G014082P05AtanP1 q11EdgeS005G014082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5f4790b6b6cee9d1 : q11EdgeS005G014082P05AtanP2 = N3.frac (215806829505783941929188769523556059642546401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanP2_exact : (q11EdgeS005G014082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G014082P05AtanP2 = N3.frac (215806829505783941929188769523556059642546401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f4790b6b6cee9d1
  have hBridge2 : q11EdgeS005G014082P05AtanP1 = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0aa7f801ba6a3b51
  have hBridge3 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge10 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14690365193070727128049 : Int) * (14690365193070727128049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (215806829505783941929188769523556059642546401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P05AtanP1 * (q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (215806829505783941929188769523556059642546401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215806829505783941929188769523556059642546401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (215806829505783941929188769523556059642546401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P05AtanP1 * (q11EdgeS005G014082P05AtanDown ^ 2)) = q11EdgeS005G014082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P05AtanDown ^ 2) 1 q11EdgeS005G014082P05AtanP1 q11EdgeS005G014082P05AtanP2 q11EdgeS005G014082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e7c18095181e3862 : q11EdgeS005G014082P05AtanP3 = N3.frac (3170281136598717209959192262782300846349880969289988653471951101649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanP3_exact : (q11EdgeS005G014082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G014082P05AtanP3 = N3.frac (3170281136598717209959192262782300846349880969289988653471951101649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7c18095181e3862
  have hBridge2 : q11EdgeS005G014082P05AtanP2 = N3.frac (215806829505783941929188769523556059642546401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f4790b6b6cee9d1
  have hBridge3 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge10 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (215806829505783941929188769523556059642546401 : Int) * (14690365193070727128049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3170281136598717209959192262782300846349880969289988653471951101649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P05AtanP2 * (q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (3170281136598717209959192262782300846349880969289988653471951101649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3170281136598717209959192262782300846349880969289988653471951101649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3170281136598717209959192262782300846349880969289988653471951101649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P05AtanP2 * (q11EdgeS005G014082P05AtanDown ^ 2)) = q11EdgeS005G014082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P05AtanDown ^ 2) 2 q11EdgeS005G014082P05AtanP2 q11EdgeS005G014082P05AtanP3 q11EdgeS005G014082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c0329d7fa715f0e4 : q11EdgeS005G014082P05AtanP4 = N3.frac (46572587661338498589534137700009945498907146339921380343900170329570342277253195438052801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanP4_exact : (q11EdgeS005G014082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G014082P05AtanP4 = N3.frac (46572587661338498589534137700009945498907146339921380343900170329570342277253195438052801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0329d7fa715f0e4
  have hBridge2 : q11EdgeS005G014082P05AtanP3 = N3.frac (3170281136598717209959192262782300846349880969289988653471951101649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7c18095181e3862
  have hBridge3 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge10 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3170281136598717209959192262782300846349880969289988653471951101649 : Int) * (14690365193070727128049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (46572587661338498589534137700009945498907146339921380343900170329570342277253195438052801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P05AtanP3 * (q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (46572587661338498589534137700009945498907146339921380343900170329570342277253195438052801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46572587661338498589534137700009945498907146339921380343900170329570342277253195438052801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (46572587661338498589534137700009945498907146339921380343900170329570342277253195438052801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P05AtanP3 * (q11EdgeS005G014082P05AtanDown ^ 2)) = q11EdgeS005G014082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P05AtanDown ^ 2) 3 q11EdgeS005G014082P05AtanP3 q11EdgeS005G014082P05AtanP4 q11EdgeS005G014082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_797d78db49da4afc : q11EdgeS005G014082P05AtanP5 = N3.frac (684168320731362296841668655989970565959337963894813109089290233224467353837829130040593300520297176103550115249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanP5_exact : (q11EdgeS005G014082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G014082P05AtanP5 = N3.frac (684168320731362296841668655989970565959337963894813109089290233224467353837829130040593300520297176103550115249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_797d78db49da4afc
  have hBridge2 : q11EdgeS005G014082P05AtanP4 = N3.frac (46572587661338498589534137700009945498907146339921380343900170329570342277253195438052801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0329d7fa715f0e4
  have hBridge3 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge10 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46572587661338498589534137700009945498907146339921380343900170329570342277253195438052801 : Int) * (14690365193070727128049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (684168320731362296841668655989970565959337963894813109089290233224467353837829130040593300520297176103550115249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P05AtanP4 * (q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (684168320731362296841668655989970565959337963894813109089290233224467353837829130040593300520297176103550115249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (684168320731362296841668655989970565959337963894813109089290233224467353837829130040593300520297176103550115249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (684168320731362296841668655989970565959337963894813109089290233224467353837829130040593300520297176103550115249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P05AtanP4 * (q11EdgeS005G014082P05AtanDown ^ 2)) = q11EdgeS005G014082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P05AtanDown ^ 2) 4 q11EdgeS005G014082P05AtanP4 q11EdgeS005G014082P05AtanP5 q11EdgeS005G014082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fd7817497f0fabae : q11EdgeS005G014082P05AtanP6 = N3.frac (10050682485073654249422819418493086006574601457202200307705076556769049406883851995324510831492925740781614573482857019941704730519201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanP6_exact : (q11EdgeS005G014082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G014082P05AtanP6 = N3.frac (10050682485073654249422819418493086006574601457202200307705076556769049406883851995324510831492925740781614573482857019941704730519201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fd7817497f0fabae
  have hBridge2 : q11EdgeS005G014082P05AtanP5 = N3.frac (684168320731362296841668655989970565959337963894813109089290233224467353837829130040593300520297176103550115249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_797d78db49da4afc
  have hBridge3 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121203816743 : Int) * (-121203816743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14690365193070727128049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P05AtanDown ^ 2) = (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanDown) := pow_two q11EdgeS005G014082P05AtanDown
  have hBridge10 : (q11EdgeS005G014082P05AtanDown ^ 2) = N3.frac (14690365193070727128049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (684168320731362296841668655989970565959337963894813109089290233224467353837829130040593300520297176103550115249 : Int) * (14690365193070727128049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10050682485073654249422819418493086006574601457202200307705076556769049406883851995324510831492925740781614573482857019941704730519201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P05AtanP5 * (q11EdgeS005G014082P05AtanDown ^ 2)) = N3.frac (10050682485073654249422819418493086006574601457202200307705076556769049406883851995324510831492925740781614573482857019941704730519201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10050682485073654249422819418493086006574601457202200307705076556769049406883851995324510831492925740781614573482857019941704730519201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10050682485073654249422819418493086006574601457202200307705076556769049406883851995324510831492925740781614573482857019941704730519201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P05AtanP5 * (q11EdgeS005G014082P05AtanDown ^ 2)) = q11EdgeS005G014082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P05AtanDown ^ 2) 5 q11EdgeS005G014082P05AtanP5 q11EdgeS005G014082P05AtanP6 q11EdgeS005G014082P05AtanP5_exact hBridge19
def q11EdgeS005G014082P05AtanSeries : QI := ⟨((-16975042821281195337877058848131363910717982899139768080197928113920236255246685008073126365123338740024214544515106761420741202457475262658692557410617212859967 : Rat) / (45045 * 2 ^ 520)), ((-16975042821132134179557098755202824464236982297393957375442517904461696682332909608485620218512323730569519385900827203131345286164335006240682019118875170245057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G014082P05AtanShifted : QI := ⟨((1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G014082P05AtanPositive : QI := ⟨((1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G014082P05AtanValue : QI := ⟨((-74320231395 : Rat) / 549755813888), ((-37160115697 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_138bdac6e90744ce : q11EdgeS005G014082P05AtanSeries.lo = N3.frac (-16975042821281195337877058848131363910717982899139768080197928113920236255246685008073126365123338740024214544515106761420741202457475262658692557410617212859967) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_175ec5d69799d120 : q11EdgeS005G014082P05AtanSeries.hi = N3.frac (-16975042821132134179557098755202824464236982297393957375442517904461696682332909608485620218512323730569519385900827203131345286164335006240682019118875170245057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanSeries_exact : atser q11EdgeS005G014082P05AtanRatio = q11EdgeS005G014082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082P05AtanRatio q11EdgeS005G014082P05AtanDown q11EdgeS005G014082P05AtanUp q11EdgeS005G014082P05AtanH0 q11EdgeS005G014082P05AtanP6 q11EdgeS005G014082P05AtanSeries
    q11EdgeS005G014082P05AtanDown_exact q11EdgeS005G014082P05AtanUp_exact q11EdgeS005G014082P05AtanH0_exact q11EdgeS005G014082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P05AtanDown = N3.frac (-121203816743) (1099511627776) := by simp only [q11EdgeS005G014082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P05AtanUp = N3.frac (-60601908371) (549755813888) := by simp only [q11EdgeS005G014082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P05AtanH0 = N3.frac (8911515708600000165367194967698930297209209551585131788272854330464904284169134963013725967448465171742058325555054282356533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7de15c9f22bb889e
  have hBridge7 : q11EdgeS005G014082P05AtanP6 = N3.frac (10050682485073654249422819418493086006574601457202200307705076556769049406883851995324510831492925740781614573482857019941704730519201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fd7817497f0fabae
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-121203816743 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-121203816743 : Int) * (8911515708600000165367194967698930297209209551585131788272854330464904284169134963013725967448465171742058325555054282356533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1080109716847520209132935194168932952140075558822209518429326912751202220851471430073949725152244155972442459356192232996158603920832019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanH0) = N3.frac (-1080109716847520209132935194168932952140075558822209518429326912751202220851471430073949725152244155972442459356192232996158603920832019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G014082P05AtanDown) = N3.frac (121203816743) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-121203816743) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (121203816743 : Int) * (10050682485073654249422819418493086006574601457202200307705076556769049406883851995324510831492925740781614573482857019941704730519201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1218181078062947022504386618321417821553405688176996243591464309877421300486263239927246903636387124586602334348074309497085476700865437246782343 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G014082P05AtanDown) * q11EdgeS005G014082P05AtanP6) = N3.frac (1218181078062947022504386618321417821553405688176996243591464309877421300486263239927246903636387124586602334348074309497085476700865437246782343) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1218181078062947022504386618321417821553405688176996243591464309877421300486263239927246903636387124586602334348074309497085476700865437246782343 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1218181078062947022504386618321417821553405688176996243591464309877421300486263239927246903636387124586602334348074309497085476700865437246782343 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G014082P05AtanDown) * q11EdgeS005G014082P05AtanP6) / (13 : Rat)) = N3.frac (1218181078062947022504386618321417821553405688176996243591464309877421300486263239927246903636387124586602334348074309497085476700865437246782343) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1080109716847520209132935194168932952140075558822209518429326912751202220851471430073949725152244155972442459356192232996158603920832019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1218181078062947022504386618321417821553405688176996243591464309877421300486263239927246903636387124586602334348074309497085476700865437246782343 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16975042821281195337877058848131363910717982899139768080197928113920236255246685008073126365123338740024214544515106761420741202457475262658692557410617212859967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanH0) - (((-q11EdgeS005G014082P05AtanDown) * q11EdgeS005G014082P05AtanP6) / (13 : Rat))) = N3.frac (-16975042821281195337877058848131363910717982899139768080197928113920236255246685008073126365123338740024214544515106761420741202457475262658692557410617212859967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1080109716847520209132935194168932952140075558822209518429326912751202220851471430073949725152244155972442459356192232996158603920832019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1218181078062947022504386618321417821553405688176996243591464309877421300486263239927246903636387124586602334348074309497085476700865437246782343 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16975042821272753343006082625265408511453015473636402978778861529952147407579234478460756560870642918982014381741721607243709047492660460305155559930497011222977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanH0) + (((-q11EdgeS005G014082P05AtanDown) * q11EdgeS005G014082P05AtanP6) / (13 : Rat))) = N3.frac (-16975042821272753343006082625265408511453015473636402978778861529952147407579234478460756560870642918982014381741721607243709047492660460305155559930497011222977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-60601908371 : Int) * 1099511627776 - (-121203816743 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G014082P05AtanUp - q11EdgeS005G014082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-16975042821272753343006082625265408511453015473636402978778861529952147407579234478460756560870642918982014381741721607243709047492660460305155559930497011222977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16975042821132134179557098755202824464236982297393957375442517904461696682332909608485620218512323730569519385900827203131345286164335006240682019118875170245057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanH0) + (((-q11EdgeS005G014082P05AtanDown) * q11EdgeS005G014082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P05AtanUp - q11EdgeS005G014082P05AtanDown)) = N3.frac (-16975042821132134179557098755202824464236982297393957375442517904461696682332909608485620218512323730569519385900827203131345286164335006240682019118875170245057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G014082P05AtanSeries.lo = N3.frac (-16975042821281195337877058848131363910717982899139768080197928113920236255246685008073126365123338740024214544515106761420741202457475262658692557410617212859967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_138bdac6e90744ce
  have hBridge53 : q11EdgeS005G014082P05AtanSeries.hi = N3.frac (-16975042821132134179557098755202824464236982297393957375442517904461696682332909608485620218512323730569519385900827203131345286164335006240682019118875170245057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_175ec5d69799d120
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-16975042821281195337877058848131363910717982899139768080197928113920236255246685008073126365123338740024214544515106761420741202457475262658692557410617212859967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16975042821281195337877058848131363910717982899139768080197928113920236255246685008073126365123338740024214544515106761420741202457475262658692557410617212859967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanH0) - (((-q11EdgeS005G014082P05AtanDown) * q11EdgeS005G014082P05AtanP6) / (13 : Rat))) = q11EdgeS005G014082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-16975042821132134179557098755202824464236982297393957375442517904461696682332909608485620218512323730569519385900827203131345286164335006240682019118875170245057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16975042821132134179557098755202824464236982297393957375442517904461696682332909608485620218512323730569519385900827203131345286164335006240682019118875170245057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G014082P05AtanDown * q11EdgeS005G014082P05AtanH0) + (((-q11EdgeS005G014082P05AtanDown) * q11EdgeS005G014082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P05AtanUp - q11EdgeS005G014082P05AtanDown)) = q11EdgeS005G014082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_84f5cb019c9d6a0c : q11EdgeS005G014082P05AtanShifted.lo = N3.frac (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c68ab9bbb2f4be5 : q11EdgeS005G014082P05AtanShifted.hi = N3.frac (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanShifted_exact : atanS q11EdgeS005G014082P05AtanReduced = q11EdgeS005G014082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082P05AtanReduced q11EdgeS005G014082P05AtanRatio q11EdgeS005G014082P05AtanIndex q11EdgeS005G014082P05AtanSeries q11EdgeS005G014082P05AtanShifted
    q11EdgeS005G014082P05AtanIndex_exact q11EdgeS005G014082P05AtanRatio_exact q11EdgeS005G014082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P05AtanSeries.lo = N3.frac (-16975042821281195337877058848131363910717982899139768080197928113920236255246685008073126365123338740024214544515106761420741202457475262658692557410617212859967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_138bdac6e90744ce
  have hBridge9 : q11EdgeS005G014082P05AtanSeries.hi = N3.frac (-16975042821132134179557098755202824464236982297393957375442517904461696682332909608485620218512323730569519385900827203131345286164335006240682019118875170245057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_175ec5d69799d120
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16975042821281195337877058848131363910717982899139768080197928113920236255246685008073126365123338740024214544515106761420741202457475262658692557410617212859967 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G014082P05AtanSeries.lo) = N3.frac (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16975042821132134179557098755202824464236982297393957375442517904461696682332909608485620218512323730569519385900827203131345286164335006240682019118875170245057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G014082P05AtanSeries.hi) = N3.frac (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082P05AtanShifted.lo = N3.frac (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84f5cb019c9d6a0c
  have hBridge21 : q11EdgeS005G014082P05AtanShifted.hi = N3.frac (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c68ab9bbb2f4be5
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G014082P05AtanSeries.lo) = q11EdgeS005G014082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G014082P05AtanSeries.hi) = q11EdgeS005G014082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c7622af31e395096 : q11EdgeS005G014082P05AtanPositive.lo = N3.frac (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7006f46cded54540 : q11EdgeS005G014082P05AtanPositive.hi = N3.frac (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P05AtanPositive_exact : atanP q11EdgeS005G014082P05AtanMagnitude = q11EdgeS005G014082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082P05AtanMagnitude q11EdgeS005G014082P05AtanReduced q11EdgeS005G014082P05AtanShifted q11EdgeS005G014082P05AtanPositive
    q11EdgeS005G014082P05AtanReduced_exact q11EdgeS005G014082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P05AtanMagnitude = N3.frac (16833408624238722563) (123759293684375000000) := by simp only [q11EdgeS005G014082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (123759293684375000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (16833408624238722563 : Int) * 1 ≤ (1 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P05AtanShifted.lo = N3.frac (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84f5cb019c9d6a0c
  have hBridge10 : q11EdgeS005G014082P05AtanShifted.hi = N3.frac (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c68ab9bbb2f4be5
  have hBridge11 : q11EdgeS005G014082P05AtanPositive.lo = N3.frac (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7622af31e395096
  have hBridge12 : q11EdgeS005G014082P05AtanPositive.hi = N3.frac (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7006f46cded54540
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G014082P05AtanShifted.lo = q11EdgeS005G014082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G014082P05AtanShifted.hi = q11EdgeS005G014082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G014082P05AtanValue_exact : atanI q11EdgeS005G014082P05AtanArgument = q11EdgeS005G014082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082P05AtanArgument q11EdgeS005G014082P05AtanMagnitude q11EdgeS005G014082P05AtanPositive q11EdgeS005G014082P05AtanValue
    q11EdgeS005G014082P05AtanMagnitude_exact q11EdgeS005G014082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P05AtanArgument = N3.frac (-16833408624238722563) (123759293684375000000) := by simp only [q11EdgeS005G014082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (123759293684375000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-16833408624238722563 : Int) * 1 < (0 : Int) * 123759293684375000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P05AtanPositive.lo = N3.frac (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7622af31e395096
  have hBridge10 : q11EdgeS005G014082P05AtanPositive.hi = N3.frac (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7006f46cded54540
  have hBridge11 : (-q11EdgeS005G014082P05AtanPositive.hi) = N3.frac (-1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-148640462790 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3923083618000057156932748372165142246193258288314565789013283940413883278878050217543169880736394400443327885400360544151053543637382018235883130625967908872393453416210235392 rfl
  have hInt14 : (-1993341210571499019667788640622450805459257257113089851090686719063934808493146448760188498827336138150793979843239482330023809057696170935605185883147244781032575493670816783 : Int) * 1099511627776 < ((-148640462790 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10821904375268113896541664617194778134966605808086419555214202027175151407026806314928520250145640875442841183252233795709965588473558734772835221900376283127606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS005G014082P05AtanPositive.hi)) = N3.frac (-148640462790) 1099511627776 := root129_rdn_cert (-148640462790 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G014082P05AtanPositive.lo) = N3.frac (-1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-148640462788 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4808290971807505043753678216323503695249323200120163095131130651672109495688114015366194584214392221357801213684837423707529958235609700322493702515432703483924862352937189375 rfl
  have hInt19 : (-1993341210557283439811947490002073955226907830534526917910134053109965352289690618557464143195778442159034120984379964401104185812478894203323243683326795062991403742231409649 : Int) * 1099511627776 ≤ (-148640462788 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9936697021460666009720734773036416685910540896280822249096355315916925190216742517105495546667643054528367854967756916153489173875331052686224650010911488516075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS005G014082P05AtanPositive.lo)) = N3.frac (-148640462788) 1099511627776 := root129_rup_cert (-148640462788 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G014082P05AtanValue.lo = N3.frac (-74320231395) (549755813888) := by simp only [q11EdgeS005G014082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G014082P05AtanValue.hi = N3.frac (-37160115697) (274877906944) := by simp only [q11EdgeS005G014082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-148640462790 : Int) * 549755813888 = (-74320231395 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G014082P05AtanPositive.hi)) = q11EdgeS005G014082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-148640462788 : Int) * 274877906944 = (-37160115697 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G014082P05AtanPositive.lo)) = q11EdgeS005G014082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G014082P05 : EV := ⟨⟨((-1761739193 : Rat) / 137438953472), ((-14093913541 : Rat) / 1099511627776)⟩, ⟨((51006562103 : Rat) / 549755813888), ((102013124207 : Rat) / 1099511627776)⟩, ⟨((-74320231395 : Rat) / 549755813888), ((-37160115697 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G014082P05AtU_exact : edge q11EdgeS005G014082P05U q11EdgeS005G014082Y = q11EdgeS005G014082P05 := by
  refine q11Edge082_exact q11EdgeS005G014082P05U q11EdgeS005G014082Y q11EdgeS005G014082P05LogArgument q11EdgeS005G014082P05AtanArgument q11EdgeS005G014082P05LogValue q11EdgeS005G014082P05AtanValue q11EdgeS005G014082P05
    q11EdgeS005G014082P05LogArgument_exact q11EdgeS005G014082P05AtanArgument_exact q11EdgeS005G014082P05LogValue_exact q11EdgeS005G014082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P05U = N3.frac (-16833408624238722563) (113832028993600002500) := by simp only [q11EdgeS005G014082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (113832028993600002500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-16833408624238722563 : Int) * 1 < (0 : Int) * 113832028993600002500 := by decide +kernel
  have hBridge19 : q11EdgeS005G014082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082P05LogValue.lo = N3.frac (51006562103) (274877906944) := by simp only [q11EdgeS005G014082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082P05LogValue.hi = N3.frac (102013124207) (549755813888) := by simp only [q11EdgeS005G014082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (51006562103 : Int) * (549755813888 : Int) = (51006562103 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.lo) = N3.frac (51006562103) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (102013124207 : Int) * (1099511627776 : Int) = (102013124207 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.hi) = N3.frac (102013124207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082P05AtanValue.lo = N3.frac (-74320231395) (549755813888) := by simp only [q11EdgeS005G014082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082P05AtanValue.hi = N3.frac (-37160115697) (274877906944) := by simp only [q11EdgeS005G014082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((102013124207 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-997498503569 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.hi) - (1 : Rat)) = N3.frac (-997498503569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-16833408624238722563 : Int) * (-997498503569 : Int) * (125159639491797965835012669440000 : Int) = (16791299912643624778416656327347 : Int) * 113832028993600002500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.hi) - (1 : Rat))) = N3.frac (16791299912643624778416656327347) (125159639491797965835012669440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (-74320231395 : Int) * (1564495493647474572937658368 : Int) = (-229945483597612802398828125 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082P05AtanValue.lo) = N3.frac (-229945483597612802398828125) (1564495493647474572937658368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((16791299912643624778416656327347 : Int) * 1564495493647474572937658368 + (-229945483597612802398828125 : Int) * 125159639491797965835012669440000) * (125159639491797965835012669440000 : Int) = (-1604338775165399413489593672653 : Int) * 125159639491797965835012669440000 * 1564495493647474572937658368 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P05AtanValue.lo)) = N3.frac (-1604338775165399413489593672653) (125159639491797965835012669440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((51006562103 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-498749251785 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.lo) - (1 : Rat)) = N3.frac (-498749251785) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (113832028993600002500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (12515963949179796583501266944000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-16833408624238722563 : Int) * (-498749251785 : Int) * (12515963949179796583501266944000 : Int) = (1679129991266045818704089504991 : Int) * 113832028993600002500 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.lo) - (1 : Rat))) = N3.frac (1679129991266045818704089504991) (12515963949179796583501266944000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (782247746823737286468829184 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (-37160115697 : Int) * (782247746823737286468829184 : Int) = (-114972741797259410028359375 : Int) * 45532811597440001 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082P05AtanValue.hi) = N3.frac (-114972741797259410028359375) (782247746823737286468829184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12515963949179796583501266944000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (782247746823737286468829184 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (12515963949179796583501266944000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1679129991266045818704089504991 : Int) * 782247746823737286468829184 + (-114972741797259410028359375 : Int) * 12515963949179796583501266944000) * (12515963949179796583501266944000 : Int) = (-160433877490104741749660495009 : Int) * 12515963949179796583501266944000 * 782247746823737286468829184 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P05AtanValue.hi)) = N3.frac (-160433877490104741749660495009) (12515963949179796583501266944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (125159639491797965835012669440000 : Nat) := by decide +kernel
  have hInt79 : (-14093913544 : Int) * 125159639491797965835012669440000 ≤ (-1604338775165399413489593672653 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1604338775165399413489593672653 : Int) * 1099511627776 < ((-14093913544 : Int)+1) * 125159639491797965835012669440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P05AtanValue.lo))) = N3.frac (-14093913544) 1099511627776 := root129_rdn_cert (-14093913544 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12515963949179796583501266944000 : Nat) := by decide +kernel
  have hInt83 : ((-14093913541 : Int)-1) * 12515963949179796583501266944000 < (-160433877490104741749660495009 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-160433877490104741749660495009 : Int) * 1099511627776 ≤ (-14093913541 : Int) * 12515963949179796583501266944000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P05AtanValue.hi))) = N3.frac (-14093913541) 1099511627776 := root129_rup_cert (-14093913541 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082P05.g.lo = N3.frac (-1761739193) (137438953472) := by simp only [q11EdgeS005G014082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-14093913544 : Int) * 137438953472 = (-1761739193 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P05AtanValue.lo))) = q11EdgeS005G014082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082P05.g.hi = N3.frac (-14093913541) (1099511627776) := by simp only [q11EdgeS005G014082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-14093913541 : Int) * 1099511627776 = (-14093913541 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P05AtanValue.hi))) = q11EdgeS005G014082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082P05.l.lo = N3.frac (51006562103) (549755813888) := by simp only [q11EdgeS005G014082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (51006562103 : Int) * 549755813888 = (51006562103 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.lo) = q11EdgeS005G014082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082P05.l.hi = N3.frac (102013124207) (1099511627776) := by simp only [q11EdgeS005G014082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (102013124207 : Int) * 1099511627776 = (102013124207 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P05LogValue.hi) = q11EdgeS005G014082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082P05.a.lo = N3.frac (-74320231395) (549755813888) := by simp only [q11EdgeS005G014082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-74320231395 : Int) * 549755813888 = (-74320231395 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082P05AtanValue.lo = q11EdgeS005G014082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082P05.a.hi = N3.frac (-37160115697) (274877906944) := by simp only [q11EdgeS005G014082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-37160115697 : Int) * 274877906944 = (-37160115697 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082P05AtanValue.hi = q11EdgeS005G014082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082P05_exact : edge (q11EdgeS005G014082X - pinnedEdge 5) q11EdgeS005G014082Y = q11EdgeS005G014082P05 := by
  rw [q11EdgeS005G014082P05U_exact]
  exact q11EdgeS005G014082P05AtU_exact

end Li2Lean.P0.Q11Data
end
