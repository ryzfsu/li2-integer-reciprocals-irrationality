/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G003.Coordinates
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

def q11EdgeS005G003082F03U : Rat := ((40260619479223709305149 : Rat) / 8202764188675058005000)
def q11EdgeS005G003082F03LogArgument : Rat := ((1704895559260001940278183314647952248397912201 : Rat) / 67285340335009982600929153190114580025000000)
def q11EdgeS005G003082F03AtanArgument : Rat := ((40260619479223709305149 : Rat) / 9163955391050000000000)
theorem q11EdgeS005G003082F03U_exact : q11EdgeS005G003082X + frequencyEdge 3 = q11EdgeS005G003082F03U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 2 + (7 : Int) * 8202764188675058005000) * (8202764188675058005000 : Int) = (40260619479223709305149 : Int) * 8202764188675058005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X + frequencyEdge 3) = N3.frac (40260619479223709305149) (8202764188675058005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082F03U = N3.frac (40260619479223709305149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40260619479223709305149 : Int) * 8202764188675058005000 = (40260619479223709305149 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X + frequencyEdge 3) = q11EdgeS005G003082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082F03LogArgument_exact : q11EdgeS005G003082F03U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082F03LogArgument := by
  have hBridge1 : q11EdgeS005G003082F03U = N3.frac (40260619479223709305149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40260619479223709305149 : Int) * (40260619479223709305149 : Int) * (67285340335009982600929153190114580025000000 : Int) = (1620917480850847581858080814647952248397912201 : Int) * 8202764188675058005000 * 8202764188675058005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F03U * q11EdgeS005G003082F03U) = N3.frac (1620917480850847581858080814647952248397912201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03U ^ 2) = (q11EdgeS005G003082F03U * q11EdgeS005G003082F03U) := pow_two q11EdgeS005G003082F03U
  have hBridge8 : (q11EdgeS005G003082F03U ^ 2) = N3.frac (1620917480850847581858080814647952248397912201) (67285340335009982600929153190114580025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1832791078210000000 : Int) * (1832791078210000000 : Int) * (2691413613400399304037166127604583201 : Int) = (3359123136366174336804100000000000000 : Int) * 1640552837735011601 * 1640552837735011601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G003082Y * q11EdgeS005G003082Y) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G003082Y ^ 2) = (q11EdgeS005G003082Y * q11EdgeS005G003082Y) := pow_two q11EdgeS005G003082Y
  have hBridge16 : (q11EdgeS005G003082Y ^ 2) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := hBridge15.trans hBridge14
  have hInt17 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1620917480850847581858080814647952248397912201 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 67285340335009982600929153190114580025000000) * (67285340335009982600929153190114580025000000 : Int) = (1704895559260001940278183314647952248397912201 : Int) * 67285340335009982600929153190114580025000000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082F03U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (1704895559260001940278183314647952248397912201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082F03LogArgument = N3.frac (1704895559260001940278183314647952248397912201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1704895559260001940278183314647952248397912201 : Int) * 67285340335009982600929153190114580025000000 = (1704895559260001940278183314647952248397912201 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082F03U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082F03AtanArgument_exact : q11EdgeS005G003082F03U / q11EdgeS005G003082Y = q11EdgeS005G003082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G003082F03U = N3.frac (40260619479223709305149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (40260619479223709305149 : Int) * 1640552837735011601 * (9163955391050000000000 : Int) = (40260619479223709305149 : Int) * 8202764188675058005000 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F03U / q11EdgeS005G003082Y) = N3.frac (40260619479223709305149) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082F03AtanArgument = N3.frac (40260619479223709305149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (40260619479223709305149 : Int) * 9163955391050000000000 = (40260619479223709305149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082F03U / q11EdgeS005G003082Y) = q11EdgeS005G003082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082F03LogK : Int := 5
def q11EdgeS005G003082F03LogDown : Rat := ((217654265659 : Rat) / 274877906944)
def q11EdgeS005G003082F03LogUp : Rat := ((870617062637 : Rat) / 1099511627776)
def q11EdgeS005G003082F03LogY : Rat := ((-57223641285 : Rat) / 492532172603)
theorem q11EdgeS005G003082F03LogK_exact : logRed q11EdgeS005G003082F03LogArgument = q11EdgeS005G003082F03LogK := by
  have hBridge1 : q11EdgeS005G003082F03LogArgument = N3.frac (1704895559260001940278183314647952248397912201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (67285340335009982600929153190114580025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-24805930597587188176261816152010425762072199 : Int) * 1704895559260001940278183314647952248397912201 + (628539897525539191579681790160332575675136921 : Int) * 67285340335009982600929153190114580025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082F03LogArgument.num = (1704895559260001940278183314647952248397912201 : Int) ∧ q11EdgeS005G003082F03LogArgument.den = (67285340335009982600929153190114580025000000 : Nat) := N3.canonical hInt2 (-24805930597587188176261816152010425762072199) (628539897525539191579681790160332575675136921) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1704895559260001940278183314647952248397912201 := by decide +kernel
  have hInt6 : (1704895559260001940278183314647952248397912201 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1704895559260001940278183314647952248397912201 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 67285340335009982600929153190114580025000000 := by decide +kernel
  have hInt9 : (67285340335009982600929153190114580025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 67285340335009982600929153190114580025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2153130890720319443229732902083666560800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1704895559260001940278183314647952248397912201 : Int) * 1 * (2153130890720319443229732902083666560800000000 : Int) = (1704895559260001940278183314647952248397912201 : Int) * 67285340335009982600929153190114580025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082F03LogArgument / pow2z (5 : Int)) = N3.frac (1704895559260001940278183314647952248397912201) (2153130890720319443229732902083666560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2153130890720319443229732902083666560800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1704895559260001940278183314647952248397912201 : Int) * 3 ≤ (4 : Int) * 2153130890720319443229732902083666560800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2153130890720319443229732902083666560800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2153130890720319443229732902083666560800000000 ≤ (1704895559260001940278183314647952248397912201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 145 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1704895559260001940278183314647952248397912201 : Int) - (Nat.log2 67285340335009982600929153190114580025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G003082F03LogDown_exact : rdn (q11EdgeS005G003082F03LogArgument / pow2z q11EdgeS005G003082F03LogK) = q11EdgeS005G003082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G003082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G003082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F03LogArgument = N3.frac (1704895559260001940278183314647952248397912201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2153130890720319443229732902083666560800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1704895559260001940278183314647952248397912201 : Int) * 1 * (2153130890720319443229732902083666560800000000 : Int) = (1704895559260001940278183314647952248397912201 : Int) * 67285340335009982600929153190114580025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F03LogArgument / pow2z q11EdgeS005G003082F03LogK) = N3.frac (1704895559260001940278183314647952248397912201) (2153130890720319443229732902083666560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2153130890720319443229732902083666560800000000 : Nat) := by decide +kernel
  have hInt17 : (870617062636 : Int) * 2153130890720319443229732902083666560800000000 ≤ (1704895559260001940278183314647952248397912201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1704895559260001940278183314647952248397912201 : Int) * 1099511627776 < ((870617062636 : Int)+1) * 2153130890720319443229732902083666560800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082F03LogArgument / pow2z q11EdgeS005G003082F03LogK)) = N3.frac (870617062636) 1099511627776 := root129_rdn_cert (870617062636 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082F03LogDown = N3.frac (217654265659) (274877906944) := by simp only [q11EdgeS005G003082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (870617062636 : Int) * 274877906944 = (217654265659 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082F03LogArgument / pow2z q11EdgeS005G003082F03LogK)) = q11EdgeS005G003082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082F03LogUp_exact : rup (q11EdgeS005G003082F03LogArgument / pow2z q11EdgeS005G003082F03LogK) = q11EdgeS005G003082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G003082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G003082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F03LogArgument = N3.frac (1704895559260001940278183314647952248397912201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2153130890720319443229732902083666560800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1704895559260001940278183314647952248397912201 : Int) * 1 * (2153130890720319443229732902083666560800000000 : Int) = (1704895559260001940278183314647952248397912201 : Int) * 67285340335009982600929153190114580025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F03LogArgument / pow2z q11EdgeS005G003082F03LogK) = N3.frac (1704895559260001940278183314647952248397912201) (2153130890720319443229732902083666560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2153130890720319443229732902083666560800000000 : Nat) := by decide +kernel
  have hInt17 : ((870617062637 : Int)-1) * 2153130890720319443229732902083666560800000000 < (1704895559260001940278183314647952248397912201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1704895559260001940278183314647952248397912201 : Int) * 1099511627776 ≤ (870617062637 : Int) * 2153130890720319443229732902083666560800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082F03LogArgument / pow2z q11EdgeS005G003082F03LogK)) = N3.frac (870617062637) 1099511627776 := root129_rup_cert (870617062637 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082F03LogUp = N3.frac (870617062637) (1099511627776) := by simp only [q11EdgeS005G003082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (870617062637 : Int) * 1099511627776 = (870617062637 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082F03LogArgument / pow2z q11EdgeS005G003082F03LogK)) = q11EdgeS005G003082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082F03LogY_exact : logCoordinate q11EdgeS005G003082F03LogDown = q11EdgeS005G003082F03LogY := by
  have hBridge1 : q11EdgeS005G003082F03LogDown = N3.frac (217654265659) (274877906944) := by simp only [q11EdgeS005G003082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((217654265659 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-57223641285 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082F03LogDown - (1 : Rat)) = N3.frac (-57223641285) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((217654265659 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (492532172603 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082F03LogDown + (1 : Rat)) = N3.frac (492532172603) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-57223641285 : Int) * 274877906944 * (492532172603 : Int) = (-57223641285 : Int) * 274877906944 * (492532172603 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082F03LogDown - (1 : Rat)) / (q11EdgeS005G003082F03LogDown + (1 : Rat))) = N3.frac (-57223641285) (492532172603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082F03LogDown = ((q11EdgeS005G003082F03LogDown - (1 : Rat)) / (q11EdgeS005G003082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082F03LogDown = N3.frac (-57223641285) (492532172603) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-57223641285 : Int) * 492532172603 = (-57223641285 : Int) * 492532172603 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082F03LogDown = q11EdgeS005G003082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082F03LogH0 : Rat := ((64983393096185655546583155659313300370714060134587237122169487094652524165114649899934997413280851632004097204637167548 : Rat) / 64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773)
def q11EdgeS005G003082F03LogH1 : Rat := ((268846726387628522725126589821887744166015363639777324251815059565195359633935534928662681811277 : Rat) / 799997838775080385791301628376592451712911653395998599885170569738424539502151867043425068253191)
def q11EdgeS005G003082F03LogH2 : Rat := ((1109965938308947908282805069666218638839360609785691712373593422862112608 : Rat) / 5496273745207766677645742635095350578146332485853957995604892867604838665)
def q11EdgeS005G003082F03LogH3 : Rat := ((654209294335979333724334706765697975891912568391 : Rat) / 4531366003965441092846176929226873779716551427837)
def q11EdgeS005G003082F03LogH4 : Rat := ((2697938257636574429812724 : Rat) / 24016206163854106995765291)
def q11EdgeS005G003082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082F03LogP1 : Rat := ((3274545121914356451225 : Rat) / 242587941049031383795609)
def q11EdgeS005G003082F03LogP2 : Rat := ((10722645755453107554263444166346775804000625 : Rat) / 58848909142408325881119180899050308827487680881)
def q11EdgeS005G003082F03LogP3 : Rat := ((35111787352534652806800516458781309029757865371567332632682015625 : Rat) / 14276035701838355006872058792455456047133331132088202585986734721051529)
def q11EdgeS005G003082F03LogP4 : Rat := ((114975131996936543611768009939646138865135343576650110897510601691447779885755000390625 : Rat) / 3463194107251430241520786270028538752003946551497829436732340128737768569273384705815692936161)
def q11EdgeS005G003082F03LogP5 : Rat := ((376491257622027799502363500720121410203712786278577011795619165988255168500587648379218065977595363759765625 : Rat) / 840129127931262831026996603893284564180368965792892117847215370613904423822137496655052345719761334673622181909117049)
def q11EdgeS005G003082F03LogP6 : Rat := ((1232837611089612403223345200392830461828625264978839428378940739909237410931247385532993802241080947559442750613657895312744140625 : Rat) / 203805195360163333418138062438477529707346727653245121969769693954144037454166152261018968005239147214149482515987298961733568747879473237841)
theorem q11EdgeS005G003082F03LogH6_exact : hsum (q11EdgeS005G003082F03LogY ^ 2) 6 0 = q11EdgeS005G003082F03LogH6 := by
  have hBridge1 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge8 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082F03LogH5_exact : hsum (q11EdgeS005G003082F03LogY ^ 2) 5 1 = q11EdgeS005G003082F03LogH5 := by
  have hBridge1 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge8 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3274545121914356451225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 242587941049031383795609 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH6)) = q11EdgeS005G003082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F03LogY ^ 2) 5 0 q11EdgeS005G003082F03LogH6 q11EdgeS005G003082F03LogH5 q11EdgeS005G003082F03LogH6_exact hBridge32
theorem q11EdgeS005G003082F03LogH4_exact : hsum (q11EdgeS005G003082F03LogY ^ 2) 4 2 = q11EdgeS005G003082F03LogH4 := by
  have hBridge1 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge8 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F03LogH4 = N3.frac (2697938257636574429812724) (24016206163854106995765291) := by simp only [q11EdgeS005G003082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2668467351539345221751699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3274545121914356451225 : Int) * (1 : Int) * (2668467351539345221751699 : Int) = (3274545121914356451225 : Int) * 242587941049031383795609 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH5) = N3.frac (3274545121914356451225) (2668467351539345221751699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2668467351539345221751699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24016206163854106995765291 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2668467351539345221751699 + (3274545121914356451225 : Int) * 9) * (24016206163854106995765291 : Int) = (2697938257636574429812724 : Int) * 9 * 2668467351539345221751699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH5)) = N3.frac (2697938257636574429812724) (24016206163854106995765291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24016206163854106995765291 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24016206163854106995765291 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2697938257636574429812724 : Int) * 24016206163854106995765291 = (2697938257636574429812724 : Int) * 24016206163854106995765291 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH5)) = q11EdgeS005G003082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F03LogY ^ 2) 4 1 q11EdgeS005G003082F03LogH5 q11EdgeS005G003082F03LogH4 q11EdgeS005G003082F03LogH5_exact hBridge32
theorem q11EdgeS005G003082F03LogH3_exact : hsum (q11EdgeS005G003082F03LogY ^ 2) 3 3 = q11EdgeS005G003082F03LogH3 := by
  have hBridge1 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge8 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F03LogH3 = N3.frac (654209294335979333724334706765697975891912568391) (4531366003965441092846176929226873779716551427837) := by simp only [q11EdgeS005G003082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F03LogH4 = N3.frac (2697938257636574429812724) (24016206163854106995765291) := by simp only [q11EdgeS005G003082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24016206163854106995765291 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (647338000566491584692310989889553397102364489691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3274545121914356451225 : Int) * (2697938257636574429812724 : Int) * (647338000566491584692310989889553397102364489691 : Int) = (981613395641107004574816696592082684221154100 : Int) * 242587941049031383795609 * 24016206163854106995765291 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH4) = N3.frac (981613395641107004574816696592082684221154100) (647338000566491584692310989889553397102364489691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (647338000566491584692310989889553397102364489691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4531366003965441092846176929226873779716551427837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 647338000566491584692310989889553397102364489691 + (981613395641107004574816696592082684221154100 : Int) * 7) * (4531366003965441092846176929226873779716551427837 : Int) = (654209294335979333724334706765697975891912568391 : Int) * 7 * 647338000566491584692310989889553397102364489691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH4)) = N3.frac (654209294335979333724334706765697975891912568391) (4531366003965441092846176929226873779716551427837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4531366003965441092846176929226873779716551427837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4531366003965441092846176929226873779716551427837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (654209294335979333724334706765697975891912568391 : Int) * 4531366003965441092846176929226873779716551427837 = (654209294335979333724334706765697975891912568391 : Int) * 4531366003965441092846176929226873779716551427837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH4)) = q11EdgeS005G003082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F03LogY ^ 2) 3 2 q11EdgeS005G003082F03LogH4 q11EdgeS005G003082F03LogH3 q11EdgeS005G003082F03LogH4_exact hBridge32
theorem q11EdgeS005G003082F03LogH2_exact : hsum (q11EdgeS005G003082F03LogY ^ 2) 2 4 = q11EdgeS005G003082F03LogH2 := by
  have hBridge1 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge8 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F03LogH2 = N3.frac (1109965938308947908282805069666218638839360609785691712373593422862112608) (5496273745207766677645742635095350578146332485853957995604892867604838665) := by simp only [q11EdgeS005G003082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F03LogH3 = N3.frac (654209294335979333724334706765697975891912568391) (4531366003965441092846176929226873779716551427837) := by simp only [q11EdgeS005G003082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4531366003965441092846176929226873779716551427837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1099254749041553335529148527019070115629266497170791599120978573520967733 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3274545121914356451225 : Int) * (654209294335979333724334706765697975891912568391 : Int) * (1099254749041553335529148527019070115629266497170791599120978573520967733 : Int) = (2142237853478914550731308529429704642018822522980022650522969868228975 : Int) * 242587941049031383795609 * 4531366003965441092846176929226873779716551427837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH3) = N3.frac (2142237853478914550731308529429704642018822522980022650522969868228975) (1099254749041553335529148527019070115629266497170791599120978573520967733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1099254749041553335529148527019070115629266497170791599120978573520967733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5496273745207766677645742635095350578146332485853957995604892867604838665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1099254749041553335529148527019070115629266497170791599120978573520967733 + (2142237853478914550731308529429704642018822522980022650522969868228975 : Int) * 5) * (5496273745207766677645742635095350578146332485853957995604892867604838665 : Int) = (1109965938308947908282805069666218638839360609785691712373593422862112608 : Int) * 5 * 1099254749041553335529148527019070115629266497170791599120978573520967733 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH3)) = N3.frac (1109965938308947908282805069666218638839360609785691712373593422862112608) (5496273745207766677645742635095350578146332485853957995604892867604838665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5496273745207766677645742635095350578146332485853957995604892867604838665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5496273745207766677645742635095350578146332485853957995604892867604838665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1109965938308947908282805069666218638839360609785691712373593422862112608 : Int) * 5496273745207766677645742635095350578146332485853957995604892867604838665 = (1109965938308947908282805069666218638839360609785691712373593422862112608 : Int) * 5496273745207766677645742635095350578146332485853957995604892867604838665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH3)) = q11EdgeS005G003082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F03LogY ^ 2) 2 3 q11EdgeS005G003082F03LogH3 q11EdgeS005G003082F03LogH2 q11EdgeS005G003082F03LogH3_exact hBridge32
theorem q11EdgeS005G003082F03LogH1_exact : hsum (q11EdgeS005G003082F03LogY ^ 2) 1 5 = q11EdgeS005G003082F03LogH1 := by
  have hBridge1 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge8 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F03LogH1 = N3.frac (268846726387628522725126589821887744166015363639777324251815059565195359633935534928662681811277) (799997838775080385791301628376592451712911653395998599885170569738424539502151867043425068253191) := by simp only [q11EdgeS005G003082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F03LogH2 = N3.frac (1109965938308947908282805069666218638839360609785691712373593422862112608) (5496273745207766677645742635095350578146332485853957995604892867604838665) := by simp only [q11EdgeS005G003082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5496273745207766677645742635095350578146332485853957995604892867604838665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (266665946258360128597100542792197483904303884465332866628390189912808179834050622347808356084397 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3274545121914356451225 : Int) * (1109965938308947908282805069666218638839360609785691712373593422862112608 : Int) * (266665946258360128597100542792197483904303884465332866628390189912808179834050622347808356084397 : Int) = (726926709756131376008682343230086753903826391481485874474956550795726599961637526951441908960 : Int) * 242587941049031383795609 * 5496273745207766677645742635095350578146332485853957995604892867604838665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH2) = N3.frac (726926709756131376008682343230086753903826391481485874474956550795726599961637526951441908960) (266665946258360128597100542792197483904303884465332866628390189912808179834050622347808356084397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (266665946258360128597100542792197483904303884465332866628390189912808179834050622347808356084397 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (799997838775080385791301628376592451712911653395998599885170569738424539502151867043425068253191 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 266665946258360128597100542792197483904303884465332866628390189912808179834050622347808356084397 + (726926709756131376008682343230086753903826391481485874474956550795726599961637526951441908960 : Int) * 3) * (799997838775080385791301628376592451712911653395998599885170569738424539502151867043425068253191 : Int) = (268846726387628522725126589821887744166015363639777324251815059565195359633935534928662681811277 : Int) * 3 * 266665946258360128597100542792197483904303884465332866628390189912808179834050622347808356084397 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH2)) = N3.frac (268846726387628522725126589821887744166015363639777324251815059565195359633935534928662681811277) (799997838775080385791301628376592451712911653395998599885170569738424539502151867043425068253191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (799997838775080385791301628376592451712911653395998599885170569738424539502151867043425068253191 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (799997838775080385791301628376592451712911653395998599885170569738424539502151867043425068253191 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (268846726387628522725126589821887744166015363639777324251815059565195359633935534928662681811277 : Int) * 799997838775080385791301628376592451712911653395998599885170569738424539502151867043425068253191 = (268846726387628522725126589821887744166015363639777324251815059565195359633935534928662681811277 : Int) * 799997838775080385791301628376592451712911653395998599885170569738424539502151867043425068253191 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH2)) = q11EdgeS005G003082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F03LogY ^ 2) 1 4 q11EdgeS005G003082F03LogH2 q11EdgeS005G003082F03LogH1 q11EdgeS005G003082F03LogH2_exact hBridge32
theorem q11EdgeS005G003082F03LogH0_exact : hsum (q11EdgeS005G003082F03LogY ^ 2) 0 6 = q11EdgeS005G003082F03LogH0 := by
  have hBridge1 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge8 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F03LogH0 = N3.frac (64983393096185655546583155659313300370714060134587237122169487094652524165114649899934997413280851632004097204637167548) (64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773) := by simp only [q11EdgeS005G003082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F03LogH1 = N3.frac (268846726387628522725126589821887744166015363639777324251815059565195359633935534928662681811277) (799997838775080385791301628376592451712911653395998599885170569738424539502151867043425068253191) := by simp only [q11EdgeS005G003082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (799997838775080385791301628376592451712911653395998599885170569738424539502151867043425068253191 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3274545121914356451225 : Int) * (268846726387628522725126589821887744166015363639777324251815059565195359633935534928662681811277 : Int) * (64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 : Int) = (293450245478417557504417159530388928825649768534544047933903557381883530810062657495966792859228862135189197635154775 : Int) * 242587941049031383795609 * 799997838775080385791301628376592451712911653395998599885170569738424539502151867043425068253191 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH1) = N3.frac (293450245478417557504417159530388928825649768534544047933903557381883530810062657495966792859228862135189197635154775) (64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 + (293450245478417557504417159530388928825649768534544047933903557381883530810062657495966792859228862135189197635154775 : Int) * 1) * (64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 : Int) = (64983393096185655546583155659313300370714060134587237122169487094652524165114649899934997413280851632004097204637167548 : Int) * 1 * 64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH1)) = N3.frac (64983393096185655546583155659313300370714060134587237122169487094652524165114649899934997413280851632004097204637167548) (64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (64983393096185655546583155659313300370714060134587237122169487094652524165114649899934997413280851632004097204637167548 : Int) * 64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 = (64983393096185655546583155659313300370714060134587237122169487094652524165114649899934997413280851632004097204637167548 : Int) * 64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082F03LogY ^ 2) * q11EdgeS005G003082F03LogH1)) = q11EdgeS005G003082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F03LogY ^ 2) 0 5 q11EdgeS005G003082F03LogH1 q11EdgeS005G003082F03LogH0 q11EdgeS005G003082F03LogH1_exact hBridge32
theorem q11EdgeS005G003082F03LogP0_exact : (q11EdgeS005G003082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082F03LogP0 := by
  have hBridge1 : q11EdgeS005G003082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082F03LogP1_exact : (q11EdgeS005G003082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082F03LogP1 := by
  have hBridge1 : q11EdgeS005G003082F03LogP1 = N3.frac (3274545121914356451225) (242587941049031383795609) := by simp only [q11EdgeS005G003082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge10 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3274545121914356451225 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 1 * 242587941049031383795609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F03LogP0 * (q11EdgeS005G003082F03LogY ^ 2)) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3274545121914356451225 : Int) * 242587941049031383795609 = (3274545121914356451225 : Int) * 242587941049031383795609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F03LogP0 * (q11EdgeS005G003082F03LogY ^ 2)) = q11EdgeS005G003082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F03LogY ^ 2) 0 q11EdgeS005G003082F03LogP0 q11EdgeS005G003082F03LogP1 q11EdgeS005G003082F03LogP0_exact hBridge19
theorem q11EdgeS005G003082F03LogP2_exact : (q11EdgeS005G003082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082F03LogP2 := by
  have hBridge1 : q11EdgeS005G003082F03LogP2 = N3.frac (10722645755453107554263444166346775804000625) (58848909142408325881119180899050308827487680881) := by simp only [q11EdgeS005G003082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F03LogP1 = N3.frac (3274545121914356451225) (242587941049031383795609) := by simp only [q11EdgeS005G003082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge10 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge9.trans hBridge8
  have hInt11 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (58848909142408325881119180899050308827487680881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3274545121914356451225 : Int) * (3274545121914356451225 : Int) * (58848909142408325881119180899050308827487680881 : Int) = (10722645755453107554263444166346775804000625 : Int) * 242587941049031383795609 * 242587941049031383795609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F03LogP1 * (q11EdgeS005G003082F03LogY ^ 2)) = N3.frac (10722645755453107554263444166346775804000625) (58848909142408325881119180899050308827487680881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58848909142408325881119180899050308827487680881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (58848909142408325881119180899050308827487680881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10722645755453107554263444166346775804000625 : Int) * 58848909142408325881119180899050308827487680881 = (10722645755453107554263444166346775804000625 : Int) * 58848909142408325881119180899050308827487680881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F03LogP1 * (q11EdgeS005G003082F03LogY ^ 2)) = q11EdgeS005G003082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F03LogY ^ 2) 1 q11EdgeS005G003082F03LogP1 q11EdgeS005G003082F03LogP2 q11EdgeS005G003082F03LogP1_exact hBridge19
theorem q11EdgeS005G003082F03LogP3_exact : (q11EdgeS005G003082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082F03LogP3 := by
  have hBridge1 : q11EdgeS005G003082F03LogP3 = N3.frac (35111787352534652806800516458781309029757865371567332632682015625) (14276035701838355006872058792455456047133331132088202585986734721051529) := by simp only [q11EdgeS005G003082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F03LogP2 = N3.frac (10722645755453107554263444166346775804000625) (58848909142408325881119180899050308827487680881) := by simp only [q11EdgeS005G003082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge10 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge9.trans hBridge8
  have hInt11 : (58848909142408325881119180899050308827487680881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14276035701838355006872058792455456047133331132088202585986734721051529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10722645755453107554263444166346775804000625 : Int) * (3274545121914356451225 : Int) * (14276035701838355006872058792455456047133331132088202585986734721051529 : Int) = (35111787352534652806800516458781309029757865371567332632682015625 : Int) * 58848909142408325881119180899050308827487680881 * 242587941049031383795609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F03LogP2 * (q11EdgeS005G003082F03LogY ^ 2)) = N3.frac (35111787352534652806800516458781309029757865371567332632682015625) (14276035701838355006872058792455456047133331132088202585986734721051529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14276035701838355006872058792455456047133331132088202585986734721051529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14276035701838355006872058792455456047133331132088202585986734721051529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35111787352534652806800516458781309029757865371567332632682015625 : Int) * 14276035701838355006872058792455456047133331132088202585986734721051529 = (35111787352534652806800516458781309029757865371567332632682015625 : Int) * 14276035701838355006872058792455456047133331132088202585986734721051529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F03LogP2 * (q11EdgeS005G003082F03LogY ^ 2)) = q11EdgeS005G003082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F03LogY ^ 2) 2 q11EdgeS005G003082F03LogP2 q11EdgeS005G003082F03LogP3 q11EdgeS005G003082F03LogP2_exact hBridge19
theorem q11EdgeS005G003082F03LogP4_exact : (q11EdgeS005G003082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082F03LogP4 := by
  have hBridge1 : q11EdgeS005G003082F03LogP4 = N3.frac (114975131996936543611768009939646138865135343576650110897510601691447779885755000390625) (3463194107251430241520786270028538752003946551497829436732340128737768569273384705815692936161) := by simp only [q11EdgeS005G003082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F03LogP3 = N3.frac (35111787352534652806800516458781309029757865371567332632682015625) (14276035701838355006872058792455456047133331132088202585986734721051529) := by simp only [q11EdgeS005G003082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge10 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge9.trans hBridge8
  have hInt11 : (14276035701838355006872058792455456047133331132088202585986734721051529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3463194107251430241520786270028538752003946551497829436732340128737768569273384705815692936161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (35111787352534652806800516458781309029757865371567332632682015625 : Int) * (3274545121914356451225 : Int) * (3463194107251430241520786270028538752003946551497829436732340128737768569273384705815692936161 : Int) = (114975131996936543611768009939646138865135343576650110897510601691447779885755000390625 : Int) * 14276035701838355006872058792455456047133331132088202585986734721051529 * 242587941049031383795609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F03LogP3 * (q11EdgeS005G003082F03LogY ^ 2)) = N3.frac (114975131996936543611768009939646138865135343576650110897510601691447779885755000390625) (3463194107251430241520786270028538752003946551497829436732340128737768569273384705815692936161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3463194107251430241520786270028538752003946551497829436732340128737768569273384705815692936161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3463194107251430241520786270028538752003946551497829436732340128737768569273384705815692936161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (114975131996936543611768009939646138865135343576650110897510601691447779885755000390625 : Int) * 3463194107251430241520786270028538752003946551497829436732340128737768569273384705815692936161 = (114975131996936543611768009939646138865135343576650110897510601691447779885755000390625 : Int) * 3463194107251430241520786270028538752003946551497829436732340128737768569273384705815692936161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F03LogP3 * (q11EdgeS005G003082F03LogY ^ 2)) = q11EdgeS005G003082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F03LogY ^ 2) 3 q11EdgeS005G003082F03LogP3 q11EdgeS005G003082F03LogP4 q11EdgeS005G003082F03LogP3_exact hBridge19
theorem q11EdgeS005G003082F03LogP5_exact : (q11EdgeS005G003082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082F03LogP5 := by
  have hBridge1 : q11EdgeS005G003082F03LogP5 = N3.frac (376491257622027799502363500720121410203712786278577011795619165988255168500587648379218065977595363759765625) (840129127931262831026996603893284564180368965792892117847215370613904423822137496655052345719761334673622181909117049) := by simp only [q11EdgeS005G003082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F03LogP4 = N3.frac (114975131996936543611768009939646138865135343576650110897510601691447779885755000390625) (3463194107251430241520786270028538752003946551497829436732340128737768569273384705815692936161) := by simp only [q11EdgeS005G003082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge10 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge9.trans hBridge8
  have hInt11 : (3463194107251430241520786270028538752003946551497829436732340128737768569273384705815692936161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (840129127931262831026996603893284564180368965792892117847215370613904423822137496655052345719761334673622181909117049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (114975131996936543611768009939646138865135343576650110897510601691447779885755000390625 : Int) * (3274545121914356451225 : Int) * (840129127931262831026996603893284564180368965792892117847215370613904423822137496655052345719761334673622181909117049 : Int) = (376491257622027799502363500720121410203712786278577011795619165988255168500587648379218065977595363759765625 : Int) * 3463194107251430241520786270028538752003946551497829436732340128737768569273384705815692936161 * 242587941049031383795609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F03LogP4 * (q11EdgeS005G003082F03LogY ^ 2)) = N3.frac (376491257622027799502363500720121410203712786278577011795619165988255168500587648379218065977595363759765625) (840129127931262831026996603893284564180368965792892117847215370613904423822137496655052345719761334673622181909117049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840129127931262831026996603893284564180368965792892117847215370613904423822137496655052345719761334673622181909117049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (840129127931262831026996603893284564180368965792892117847215370613904423822137496655052345719761334673622181909117049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (376491257622027799502363500720121410203712786278577011795619165988255168500587648379218065977595363759765625 : Int) * 840129127931262831026996603893284564180368965792892117847215370613904423822137496655052345719761334673622181909117049 = (376491257622027799502363500720121410203712786278577011795619165988255168500587648379218065977595363759765625 : Int) * 840129127931262831026996603893284564180368965792892117847215370613904423822137496655052345719761334673622181909117049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F03LogP4 * (q11EdgeS005G003082F03LogY ^ 2)) = q11EdgeS005G003082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F03LogY ^ 2) 4 q11EdgeS005G003082F03LogP4 q11EdgeS005G003082F03LogP5 q11EdgeS005G003082F03LogP4_exact hBridge19
theorem q11EdgeS005G003082F03LogP6_exact : (q11EdgeS005G003082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082F03LogP6 := by
  have hBridge1 : q11EdgeS005G003082F03LogP6 = N3.frac (1232837611089612403223345200392830461828625264978839428378940739909237410931247385532993802241080947559442750613657895312744140625) (203805195360163333418138062438477529707346727653245121969769693954144037454166152261018968005239147214149482515987298961733568747879473237841) := by simp only [q11EdgeS005G003082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F03LogP5 = N3.frac (376491257622027799502363500720121410203712786278577011795619165988255168500587648379218065977595363759765625) (840129127931262831026996603893284564180368965792892117847215370613904423822137496655052345719761334673622181909117049) := by simp only [q11EdgeS005G003082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge10 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge9.trans hBridge8
  have hInt11 : (840129127931262831026996603893284564180368965792892117847215370613904423822137496655052345719761334673622181909117049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (203805195360163333418138062438477529707346727653245121969769693954144037454166152261018968005239147214149482515987298961733568747879473237841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (376491257622027799502363500720121410203712786278577011795619165988255168500587648379218065977595363759765625 : Int) * (3274545121914356451225 : Int) * (203805195360163333418138062438477529707346727653245121969769693954144037454166152261018968005239147214149482515987298961733568747879473237841 : Int) = (1232837611089612403223345200392830461828625264978839428378940739909237410931247385532993802241080947559442750613657895312744140625 : Int) * 840129127931262831026996603893284564180368965792892117847215370613904423822137496655052345719761334673622181909117049 * 242587941049031383795609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F03LogP5 * (q11EdgeS005G003082F03LogY ^ 2)) = N3.frac (1232837611089612403223345200392830461828625264978839428378940739909237410931247385532993802241080947559442750613657895312744140625) (203805195360163333418138062438477529707346727653245121969769693954144037454166152261018968005239147214149482515987298961733568747879473237841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (203805195360163333418138062438477529707346727653245121969769693954144037454166152261018968005239147214149482515987298961733568747879473237841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (203805195360163333418138062438477529707346727653245121969769693954144037454166152261018968005239147214149482515987298961733568747879473237841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1232837611089612403223345200392830461828625264978839428378940739909237410931247385532993802241080947559442750613657895312744140625 : Int) * 203805195360163333418138062438477529707346727653245121969769693954144037454166152261018968005239147214149482515987298961733568747879473237841 = (1232837611089612403223345200392830461828625264978839428378940739909237410931247385532993802241080947559442750613657895312744140625 : Int) * 203805195360163333418138062438477529707346727653245121969769693954144037454166152261018968005239147214149482515987298961733568747879473237841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F03LogP5 * (q11EdgeS005G003082F03LogY ^ 2)) = q11EdgeS005G003082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F03LogY ^ 2) 5 q11EdgeS005G003082F03LogP5 q11EdgeS005G003082F03LogP6 q11EdgeS005G003082F03LogP5_exact hBridge19
def q11EdgeS005G003082F03LogPositive : QI := ⟨((1776984922881 : Rat) / 549755813888), ((444246230721 : Rat) / 137438953472)⟩
theorem q11EdgeS005G003082F03LogPositive_exact : logPos q11EdgeS005G003082F03LogArgument q11EdgeS005G003082F03LogK = q11EdgeS005G003082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082F03LogArgument q11EdgeS005G003082F03LogK q11EdgeS005G003082F03LogDown q11EdgeS005G003082F03LogUp q11EdgeS005G003082F03LogY q11EdgeS005G003082F03LogH0 q11EdgeS005G003082F03LogP6 q11EdgeS005G003082F03LogPositive
    q11EdgeS005G003082F03LogDown_exact q11EdgeS005G003082F03LogUp_exact q11EdgeS005G003082F03LogY_exact q11EdgeS005G003082F03LogH0_exact q11EdgeS005G003082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F03LogDown = N3.frac (217654265659) (274877906944) := by simp only [q11EdgeS005G003082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082F03LogUp = N3.frac (870617062637) (1099511627776) := by simp only [q11EdgeS005G003082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082F03LogY = N3.frac (-57223641285) (492532172603) := by simp only [q11EdgeS005G003082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082F03LogH0 = N3.frac (64983393096185655546583155659313300370714060134587237122169487094652524165114649899934997413280851632004097204637167548) (64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773) := by simp only [q11EdgeS005G003082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082F03LogP6 = N3.frac (1232837611089612403223345200392830461828625264978839428378940739909237410931247385532993802241080947559442750613657895312744140625) (203805195360163333418138062438477529707346727653245121969769693954144037454166152261018968005239147214149482515987298961733568747879473237841) := by simp only [q11EdgeS005G003082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (217654265659 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (492532172603 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-57223641285 : Int) * 1 < (0 : Int) * 492532172603 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G003082F03LogY) = N3.frac (57223641285) (492532172603) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57223641285) (492532172603))
  have hInt18 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-57223641285 : Int) * (64983393096185655546583155659313300370714060134587237122169487094652524165114649899934997413280851632004097204637167548 : Int) * (31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119 : Int) = (-3718586376018273454760245106871861969843198896447538878618262450476832884544314836772241436794986348749109284088428514345195019180 : Int) * 492532172603 * 64689942850707237989078738499782911441888410366052693074235583537270640634304587242439030620421622769868908007002012773 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogH0) = N3.frac (-3718586376018273454760245106871861969843198896447538878618262450476832884544314836772241436794986348749109284088428514345195019180) (31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3718586376018273454760245106871861969843198896447538878618262450476832884544314836772241436794986348749109284088428514345195019180 : Int) * (31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119 : Int) = (-7437172752036546909520490213743723939686397792895077757236524900953665769088629673544482873589972697498218568176857028690390038360 : Int) * 1 * 31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogH0)) = N3.frac (-7437172752036546909520490213743723939686397792895077757236524900953665769088629673544482873589972697498218568176857028690390038360) (31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (203805195360163333418138062438477529707346727653245121969769693954144037454166152261018968005239147214149482515987298961733568747879473237841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (100380615658520101685374214139832205730355958541675359547082394250780956622498660006864573058213382263971999526407387039176320774629739303021022683070123 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57223641285 : Int) * (1232837611089612403223345200392830461828625264978839428378940739909237410931247385532993802241080947559442750613657895312744140625 : Int) * (100380615658520101685374214139832205730355958541675359547082394250780956622498660006864573058213382263971999526407387039176320774629739303021022683070123 : Int) = (70547457219648318151739483485005771433502137307837180565170953948838685061031838187334135871571845233789448175609673023084553592110595703125 : Int) * 492532172603 * 203805195360163333418138062438477529707346727653245121969769693954144037454166152261018968005239147214149482515987298961733568747879473237841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G003082F03LogY) * q11EdgeS005G003082F03LogP6) = N3.frac (70547457219648318151739483485005771433502137307837180565170953948838685061031838187334135871571845233789448175609673023084553592110595703125) (100380615658520101685374214139832205730355958541675359547082394250780956622498660006864573058213382263971999526407387039176320774629739303021022683070123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (492532172603 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-57223641285 : Int) * (-57223641285 : Int) * (242587941049031383795609 : Int) = (3274545121914356451225 : Int) * 492532172603 * 492532172603 := by decide +kernel
  have hBridge37 : (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) = N3.frac (3274545121914356451225) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G003082F03LogY ^ 2) = (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogY) := pow_two q11EdgeS005G003082F03LogY
  have hBridge39 : (q11EdgeS005G003082F03LogY ^ 2) = N3.frac (3274545121914356451225) (242587941049031383795609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 242587941049031383795609 - (3274545121914356451225 : Int) * 1) * (242587941049031383795609 : Int) = (239313395927117027344384 : Int) * 1 * 242587941049031383795609 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G003082F03LogY ^ 2)) = N3.frac (239313395927117027344384) (242587941049031383795609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (100380615658520101685374214139832205730355958541675359547082394250780956622498660006864573058213382263971999526407387039176320774629739303021022683070123 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (242587941049031383795609 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (99025639587088214175486293847631538706329218714090574802021777496513431227532321235771980658433909485960344830172542306183954988102571953016105544450048 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (239313395927117027344384 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (70547457219648318151739483485005771433502137307837180565170953948838685061031838187334135871571845233789448175609673023084553592110595703125 : Int) * 242587941049031383795609 * (99025639587088214175486293847631538706329218714090574802021777496513431227532321235771980658433909485960344830172542306183954988102571953016105544450048 : Int) = (70547457219648318151739483485005771433502137307837180565170953948838685061031838187334135871571845233789448175609673023084553592110595703125 : Int) * 100380615658520101685374214139832205730355958541675359547082394250780956622498660006864573058213382263971999526407387039176320774629739303021022683070123 * (239313395927117027344384 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G003082F03LogY) * q11EdgeS005G003082F03LogP6) / ((1 : Rat) - (q11EdgeS005G003082F03LogY ^ 2))) = N3.frac (70547457219648318151739483485005771433502137307837180565170953948838685061031838187334135871571845233789448175609673023084553592110595703125) (99025639587088214175486293847631538706329218714090574802021777496513431227532321235771980658433909485960344830172542306183954988102571953016105544450048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (99025639587088214175486293847631538706329218714090574802021777496513431227532321235771980658433909485960344830172542306183954988102571953016105544450048 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (49512819793544107087743146923815769353164609357045287401010888748256715613766160617885990329216954742980172415086271153091977494051285976508052772225024 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (70547457219648318151739483485005771433502137307837180565170953948838685061031838187334135871571845233789448175609673023084553592110595703125 : Int) * (49512819793544107087743146923815769353164609357045287401010888748256715613766160617885990329216954742980172415086271153091977494051285976508052772225024 : Int) = (70547457219648318151739483485005771433502137307837180565170953948838685061031838187334135871571845233789448175609673023084553592110595703125 : Int) * 1 * 99025639587088214175486293847631538706329218714090574802021777496513431227532321235771980658433909485960344830172542306183954988102571953016105544450048 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G003082F03LogY) * q11EdgeS005G003082F03LogP6) / ((1 : Rat) - (q11EdgeS005G003082F03LogY ^ 2)))) = N3.frac (70547457219648318151739483485005771433502137307837180565170953948838685061031838187334135871571845233789448175609673023084553592110595703125) (49512819793544107087743146923815769353164609357045287401010888748256715613766160617885990329216954742980172415086271153091977494051285976508052772225024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G003082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G003082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G003082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G003082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((870617062637 : Int) * 274877906944 - (217654265659 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G003082F03LogUp - q11EdgeS005G003082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (870617062636 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (217654265659 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (870617062636 : Int) = (1 : Int) * 1099511627776 * (217654265659 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082F03LogUp - q11EdgeS005G003082F03LogDown) / q11EdgeS005G003082F03LogDown) = N3.frac (1) (870617062636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (49512819793544107087743146923815769353164609357045287401010888748256715613766160617885990329216954742980172415086271153091977494051285976508052772225024 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-7437172752036546909520490213743723939686397792895077757236524900953665769088629673544482873589972697498218568176857028690390038360 : Int) * 49512819793544107087743146923815769353164609357045287401010888748256715613766160617885990329216954742980172415086271153091977494051285976508052772225024 - (70547457219648318151739483485005771433502137307837180565170953948838685061031838187334135871571845233789448175609673023084553592110595703125 : Int) * 31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119) * (3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848 : Int) = (-889907533698676503560353521624341584921399180289843162675936074293814990067891322326108428870690908314462125211287042582052267813086850128217735214425745 : Int) * 31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119 * 49512819793544107087743146923815769353164609357045287401010888748256715613766160617885990329216954742980172415086271153091977494051285976508052772225024 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082F03LogY) * q11EdgeS005G003082F03LogP6) / ((1 : Rat) - (q11EdgeS005G003082F03LogY ^ 2))))) = N3.frac (-889907533698676503560353521624341584921399180289843162675936074293814990067891322326108428870690908314462125211287042582052267813086850128217735214425745) (3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G003082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (363587105188645958495733481706029342669837467240570748317512362824989996171950756795618176970453788300463988872684753302391268448061849612342840524800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-889907533698676503560353521624341584921399180289843162675936074293814990067891322326108428870690908314462125211287042582052267813086850128217735214425745 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848) * (363587105188645958495733481706029342669837467240570748317512362824989996171950756795618176970453788300463988872684753302391268448061849612342840524800000000000000000000 : Int) = (1175228688360825321302684057403911381974488099369416758578972253733138885296260729981229155417096375705175927510126616554529827800828879363274265011029862957066525419583 : Int) * 3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082F03LogY) * q11EdgeS005G003082F03LogP6) / ((1 : Rat) - (q11EdgeS005G003082F03LogY ^ 2))))) + ((q11EdgeS005G003082F03LogK : Rat) * L2.lo)) = N3.frac (1175228688360825321302684057403911381974488099369416758578972253733138885296260729981229155417096375705175927510126616554529827800828879363274265011029862957066525419583) (363587105188645958495733481706029342669837467240570748317512362824989996171950756795618176970453788300463988872684753302391268448061849612342840524800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (49512819793544107087743146923815769353164609357045287401010888748256715613766160617885990329216954742980172415086271153091977494051285976508052772225024 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-7437172752036546909520490213743723939686397792895077757236524900953665769088629673544482873589972697498218568176857028690390038360 : Int) * 49512819793544107087743146923815769353164609357045287401010888748256715613766160617885990329216954742980172415086271153091977494051285976508052772225024 + (70547457219648318151739483485005771433502137307837180565170953948838685061031838187334135871571845233789448175609673023084553592110595703125 : Int) * 31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119) * (3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848 : Int) = (-889907533687812195148527680628973704464708291489083833530529148486778663159770164826709525789841451390240061045283467563008378167531828875032703476144495 : Int) * 31861878097822743201858327859732578216326046138677959437032383123063408456419692366567652436241504882722427946187844087679646658119 * 49512819793544107087743146923815769353164609357045287401010888748256715613766160617885990329216954742980172415086271153091977494051285976508052772225024 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082F03LogY) * q11EdgeS005G003082F03LogP6) / ((1 : Rat) - (q11EdgeS005G003082F03LogY ^ 2))))) = N3.frac (-889907533687812195148527680628973704464708291489083833530529148486778663159770164826709525789841451390240061045283467563008378167531828875032703476144495) (3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (870617062636 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-889907533687812195148527680628973704464708291489083833530529148486778663159770164826709525789841451390240061045283467563008378167531828875032703476144495 : Int) * 870617062636 + (1 : Int) * 3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848) * (3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848 : Int) = (-889907533683433131967110484761550093438058784329247597324493663160120466141962174981761928350968206238715197409151718971821394544193235629546085944105327 : Int) * 3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848 * 870617062636 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082F03LogY) * q11EdgeS005G003082F03LogP6) / ((1 : Rat) - (q11EdgeS005G003082F03LogY ^ 2))))) + ((q11EdgeS005G003082F03LogUp - q11EdgeS005G003082F03LogDown) / q11EdgeS005G003082F03LogDown)) = N3.frac (-889907533683433131967110484761550093438058784329247597324493663160120466141962174981761928350968206238715197409151718971821394544193235629546085944105327) (3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G003082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (363587105188645958495733481706029342669837467240570748317512362824989996171950756795618176970453788300463988872684753302391268448061849612342840524800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-889907533683433131967110484761550093438058784329247597324493663160120466141962174981761928350968206238715197409151718971821394544193235629546085944105327 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848) * (363587105188645958495733481706029342669837467240570748317512362824989996171950756795618176970453788300463988872684753302391268448061849612342840524800000000000000000000 : Int) = (1175228688362279042502893243241018656288617118870746622752137650016875777955955243255653263543834225313943726322886383246336453133537412544713861244925180330433415403457 : Int) * 3812487124102896245756222313133814240193674920492487129877838433615767102259994367577221255349705515209473275961642878788082267041949020191120063461326848 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082F03LogY) * q11EdgeS005G003082F03LogP6) / ((1 : Rat) - (q11EdgeS005G003082F03LogY ^ 2))))) + ((q11EdgeS005G003082F03LogUp - q11EdgeS005G003082F03LogDown) / q11EdgeS005G003082F03LogDown)) + ((q11EdgeS005G003082F03LogK : Rat) * L2.hi)) = N3.frac (1175228688362279042502893243241018656288617118870746622752137650016875777955955243255653263543834225313943726322886383246336453133537412544713861244925180330433415403457) (363587105188645958495733481706029342669837467240570748317512362824989996171950756795618176970453788300463988872684753302391268448061849612342840524800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (363587105188645958495733481706029342669837467240570748317512362824989996171950756795618176970453788300463988872684753302391268448061849612342840524800000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3553969845762 : Int) * 363587105188645958495733481706029342669837467240570748317512362824989996171950756795618176970453788300463988872684753302391268448061849612342840524800000000000000000000 ≤ (1175228688360825321302684057403911381974488099369416758578972253733138885296260729981229155417096375705175927510126616554529827800828879363274265011029862957066525419583 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1175228688360825321302684057403911381974488099369416758578972253733138885296260729981229155417096375705175927510126616554529827800828879363274265011029862957066525419583 : Int) * 1099511627776 < ((3553969845762 : Int)+1) * 363587105188645958495733481706029342669837467240570748317512362824989996171950756795618176970453788300463988872684753302391268448061849612342840524800000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082F03LogY) * q11EdgeS005G003082F03LogP6) / ((1 : Rat) - (q11EdgeS005G003082F03LogY ^ 2))))) + ((q11EdgeS005G003082F03LogK : Rat) * L2.lo))) = N3.frac (3553969845762) 1099511627776 := root129_rdn_cert (3553969845762 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (363587105188645958495733481706029342669837467240570748317512362824989996171950756795618176970453788300463988872684753302391268448061849612342840524800000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3553969845768 : Int)-1) * 363587105188645958495733481706029342669837467240570748317512362824989996171950756795618176970453788300463988872684753302391268448061849612342840524800000000000000000000 < (1175228688362279042502893243241018656288617118870746622752137650016875777955955243255653263543834225313943726322886383246336453133537412544713861244925180330433415403457 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1175228688362279042502893243241018656288617118870746622752137650016875777955955243255653263543834225313943726322886383246336453133537412544713861244925180330433415403457 : Int) * 1099511627776 ≤ (3553969845768 : Int) * 363587105188645958495733481706029342669837467240570748317512362824989996171950756795618176970453788300463988872684753302391268448061849612342840524800000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082F03LogY) * q11EdgeS005G003082F03LogP6) / ((1 : Rat) - (q11EdgeS005G003082F03LogY ^ 2))))) + ((q11EdgeS005G003082F03LogUp - q11EdgeS005G003082F03LogDown) / q11EdgeS005G003082F03LogDown)) + ((q11EdgeS005G003082F03LogK : Rat) * L2.hi))) = N3.frac (3553969845768) 1099511627776 := root129_rup_cert (3553969845768 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G003082F03LogPositive.lo = N3.frac (1776984922881) (549755813888) := by simp only [q11EdgeS005G003082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G003082F03LogPositive.hi = N3.frac (444246230721) (137438953472) := by simp only [q11EdgeS005G003082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3553969845762 : Int) * 549755813888 = (1776984922881 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082F03LogY) * q11EdgeS005G003082F03LogP6) / ((1 : Rat) - (q11EdgeS005G003082F03LogY ^ 2))))) + ((q11EdgeS005G003082F03LogK : Rat) * L2.lo))) = q11EdgeS005G003082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3553969845768 : Int) * 137438953472 = (444246230721 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G003082F03LogY * q11EdgeS005G003082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082F03LogY) * q11EdgeS005G003082F03LogP6) / ((1 : Rat) - (q11EdgeS005G003082F03LogY ^ 2))))) + ((q11EdgeS005G003082F03LogUp - q11EdgeS005G003082F03LogDown) / q11EdgeS005G003082F03LogDown)) + ((q11EdgeS005G003082F03LogK : Rat) * L2.hi))) = q11EdgeS005G003082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G003082F03LogValue : QI := ⟨((1776984922881 : Rat) / 549755813888), ((444246230721 : Rat) / 137438953472)⟩
theorem q11EdgeS005G003082F03LogValue_exact : logI q11EdgeS005G003082F03LogArgument = q11EdgeS005G003082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082F03LogArgument q11EdgeS005G003082F03LogK q11EdgeS005G003082F03LogPositive q11EdgeS005G003082F03LogValue q11EdgeS005G003082F03LogK_exact q11EdgeS005G003082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F03LogArgument = N3.frac (1704895559260001940278183314647952248397912201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 67285340335009982600929153190114580025000000 < (1704895559260001940278183314647952248397912201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082F03LogPositive.lo = N3.frac (1776984922881) (549755813888) := by simp only [q11EdgeS005G003082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082F03LogPositive.hi = N3.frac (444246230721) (137438953472) := by simp only [q11EdgeS005G003082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082F03LogValue.lo = N3.frac (1776984922881) (549755813888) := by simp only [q11EdgeS005G003082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082F03LogValue.hi = N3.frac (444246230721) (137438953472) := by simp only [q11EdgeS005G003082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1776984922881 : Int) * 549755813888 = (1776984922881 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082F03LogPositive.lo = q11EdgeS005G003082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (444246230721 : Int) * 137438953472 = (444246230721 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082F03LogPositive.hi = q11EdgeS005G003082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082F03AtanMagnitude : Rat := ((40260619479223709305149 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082F03AtanReduced : Rat := ((9163955391050000000000 : Rat) / 40260619479223709305149)
def q11EdgeS005G003082F03AtanRatio : Rat := ((-3604797915023709305149 : Rat) / 170206433307944837220596)
def q11EdgeS005G003082F03AtanDown : Rat := ((-23286530047 : Rat) / 1099511627776)
def q11EdgeS005G003082F03AtanUp : Rat := ((-11643265023 : Rat) / 549755813888)
def q11EdgeS005G003082F03AtanIndex : Nat := 1
theorem q11EdgeS005G003082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082F03AtanArgument = q11EdgeS005G003082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082F03AtanArgument = N3.frac (40260619479223709305149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9163955391050000000000 ≤ (40260619479223709305149 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082F03AtanMagnitude = N3.frac (40260619479223709305149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (40260619479223709305149 : Int) * 9163955391050000000000 = (40260619479223709305149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082F03AtanArgument = q11EdgeS005G003082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082F03AtanMagnitude = q11EdgeS005G003082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G003082F03AtanMagnitude = N3.frac (40260619479223709305149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9163955391050000000000 < (40260619479223709305149 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G003082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (40260619479223709305149 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (40260619479223709305149 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9163955391050000000000 * (40260619479223709305149 : Int) = (9163955391050000000000 : Int) * 1 * (40260619479223709305149 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G003082F03AtanMagnitude) = N3.frac (9163955391050000000000) (40260619479223709305149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G003082F03AtanReduced = N3.frac (9163955391050000000000) (40260619479223709305149) := by simp only [q11EdgeS005G003082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (40260619479223709305149 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (40260619479223709305149 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9163955391050000000000 : Int) * 40260619479223709305149 = (9163955391050000000000 : Int) * 40260619479223709305149 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G003082F03AtanMagnitude) = q11EdgeS005G003082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G003082F03AtanIndex_exact : atIdx q11EdgeS005G003082F03AtanReduced = q11EdgeS005G003082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G003082F03AtanReduced = N3.frac (9163955391050000000000) (40260619479223709305149) := by simp only [q11EdgeS005G003082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (40260619479223709305149 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 40260619479223709305149 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (40260619479223709305149 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9163955391050000000000 : Int) * 8 < (3 : Int) * 40260619479223709305149 := by decide +kernel
  have hBridge25 : q11EdgeS005G003082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G003082F03AtanIndex]
theorem q11EdgeS005G003082F03AtanRatio_exact : (q11EdgeS005G003082F03AtanReduced - (q11EdgeS005G003082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082F03AtanReduced * ((q11EdgeS005G003082F03AtanIndex : Rat) / 4)) = q11EdgeS005G003082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G003082F03AtanReduced = N3.frac (9163955391050000000000) (40260619479223709305149) := by simp only [q11EdgeS005G003082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G003082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G003082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (40260619479223709305149 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (161042477916894837220596 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9163955391050000000000 : Int) * 4 - (1 : Int) * 40260619479223709305149) * (161042477916894837220596 : Int) = (-3604797915023709305149 : Int) * 40260619479223709305149 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082F03AtanReduced - ((q11EdgeS005G003082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3604797915023709305149) (161042477916894837220596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (40260619479223709305149 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40260619479223709305149 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9163955391050000000000 : Int) * (1 : Int) * (40260619479223709305149 : Int) = (2290988847762500000000 : Int) * 40260619479223709305149 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082F03AtanReduced * ((q11EdgeS005G003082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2290988847762500000000) (40260619479223709305149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (40260619479223709305149 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40260619479223709305149 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 40260619479223709305149 + (2290988847762500000000 : Int) * 1) * (40260619479223709305149 : Int) = (42551608326986209305149 : Int) * 1 * 40260619479223709305149 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082F03AtanReduced * ((q11EdgeS005G003082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (42551608326986209305149) (40260619479223709305149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (161042477916894837220596 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (40260619479223709305149 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (170206433307944837220596 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42551608326986209305149 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-3604797915023709305149 : Int) * 40260619479223709305149 * (170206433307944837220596 : Int) = (-3604797915023709305149 : Int) * 161042477916894837220596 * (42551608326986209305149 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082F03AtanReduced - ((q11EdgeS005G003082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082F03AtanReduced * ((q11EdgeS005G003082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3604797915023709305149) (170206433307944837220596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082F03AtanRatio = N3.frac (-3604797915023709305149) (170206433307944837220596) := by simp only [q11EdgeS005G003082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (170206433307944837220596 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (170206433307944837220596 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-3604797915023709305149 : Int) * 170206433307944837220596 = (-3604797915023709305149 : Int) * 170206433307944837220596 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082F03AtanReduced - ((q11EdgeS005G003082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082F03AtanReduced * ((q11EdgeS005G003082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082F03AtanDown_exact : rdn q11EdgeS005G003082F03AtanRatio = q11EdgeS005G003082F03AtanDown := by
  have hBridge1 : q11EdgeS005G003082F03AtanRatio = N3.frac (-3604797915023709305149) (170206433307944837220596) := by simp only [q11EdgeS005G003082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (170206433307944837220596 : Nat) := by decide +kernel
  have hInt3 : (-23286530047 : Int) * 170206433307944837220596 ≤ (-3604797915023709305149 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3604797915023709305149 : Int) * 1099511627776 < ((-23286530047 : Int)+1) * 170206433307944837220596 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082F03AtanRatio) = N3.frac (-23286530047) 1099511627776 := root129_rdn_cert (-23286530047 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-23286530047 : Int) * 1099511627776 = (-23286530047 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082F03AtanRatio) = q11EdgeS005G003082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082F03AtanUp_exact : rup q11EdgeS005G003082F03AtanRatio = q11EdgeS005G003082F03AtanUp := by
  have hBridge1 : q11EdgeS005G003082F03AtanRatio = N3.frac (-3604797915023709305149) (170206433307944837220596) := by simp only [q11EdgeS005G003082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (170206433307944837220596 : Nat) := by decide +kernel
  have hInt3 : ((-23286530046 : Int)-1) * 170206433307944837220596 < (-3604797915023709305149 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3604797915023709305149 : Int) * 1099511627776 ≤ (-23286530046 : Int) * 170206433307944837220596 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082F03AtanRatio) = N3.frac (-23286530046) 1099511627776 := root129_rup_cert (-23286530046 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082F03AtanUp = N3.frac (-11643265023) (549755813888) := by simp only [q11EdgeS005G003082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-23286530046 : Int) * 549755813888 = (-11643265023 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082F03AtanRatio) = q11EdgeS005G003082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082F03AtanH0 : Rat := ((813287126426607175440045129761325838584239142482393294726914407571958727675737490931220538476172904741963875056968198303343 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G003082F03AtanH1 : Rat := ((224218298126751708368774874519625594183127908574832133714342131790257830026971901311147220796690833 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G003082F03AtanH2 : Rat := ((111275714230660694169381763495628851362691796297421908288697842632184540783 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G003082F03AtanH3 : Rat := ((13148927534269293446355583859365433774983747165469 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G003082F03AtanH4 : Rat := ((1208482150311477492488005 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G003082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082F03AtanP1 : Rat := ((542262481629833822209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G003082F03AtanP2 : Rat := ((294048598983345863494221124656398221639681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G003082F03AtanP3 : Rat := ((159451523004484958632345872958763623516091250851071619413475329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G003082F03AtanP4 : Rat := ((86464578564068549986119292865589623526090413950985886190993159014623782224193781761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G003082F03AtanP5 : Rat := ((46886496945229545372243226938906116901684333177265492495176048144783700962446839206908409961021020930049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G003082F03AtanP6 : Rat := ((25424788188449795969059207866012605696526814125132618991131598679763391789635432661688991435886334146617896508137149691658241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G003082F03AtanH6_exact : hsum (-q11EdgeS005G003082F03AtanDown ^ 2) 6 0 = q11EdgeS005G003082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge8 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (-542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082F03AtanH5_exact : hsum (-q11EdgeS005G003082F03AtanDown ^ 2) 5 1 = q11EdgeS005G003082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge8 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (-542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-542262481629833822209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH6)) = q11EdgeS005G003082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F03AtanDown ^ 2) 5 0 q11EdgeS005G003082F03AtanH6 q11EdgeS005G003082F03AtanH5 q11EdgeS005G003082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_965ada39ee316b58 : q11EdgeS005G003082F03AtanH4 = N3.frac (1208482150311477492488005) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanH4_exact : hsum (-q11EdgeS005G003082F03AtanDown ^ 2) 4 2 = q11EdgeS005G003082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge8 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (-542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F03AtanH4 = N3.frac (1208482150311477492488005) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_965ada39ee316b58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-542262481629833822209 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-49296589239075802019 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH5) = N3.frac (-49296589239075802019) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-49296589239075802019 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208482150311477492488005 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH5)) = N3.frac (1208482150311477492488005) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208482150311477492488005 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208482150311477492488005 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH5)) = q11EdgeS005G003082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F03AtanDown ^ 2) 4 1 q11EdgeS005G003082F03AtanH5 q11EdgeS005G003082F03AtanH4 q11EdgeS005G003082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_20ce119f1b0c592e : q11EdgeS005G003082F03AtanH3 = N3.frac (13148927534269293446355583859365433774983747165469) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanH3_exact : hsum (-q11EdgeS005G003082F03AtanDown ^ 2) 3 3 = q11EdgeS005G003082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge8 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (-542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F03AtanH3 = N3.frac (13148927534269293446355583859365433774983747165469) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20ce119f1b0c592e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F03AtanH4 = N3.frac (1208482150311477492488005) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_965ada39ee316b58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-542262481629833822209 : Int) * (1208482150311477492488005 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-655314529833259639654233583016200274235103045 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH4) = N3.frac (-655314529833259639654233583016200274235103045) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-655314529833259639654233583016200274235103045 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13148927534269293446355583859365433774983747165469 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH4)) = N3.frac (13148927534269293446355583859365433774983747165469) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13148927534269293446355583859365433774983747165469 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13148927534269293446355583859365433774983747165469 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH4)) = q11EdgeS005G003082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F03AtanDown ^ 2) 3 2 q11EdgeS005G003082F03AtanH4 q11EdgeS005G003082F03AtanH3 q11EdgeS005G003082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c00b18bc90613eaf : q11EdgeS005G003082F03AtanH2 = N3.frac (111275714230660694169381763495628851362691796297421908288697842632184540783) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanH2_exact : hsum (-q11EdgeS005G003082F03AtanDown ^ 2) 2 4 = q11EdgeS005G003082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge8 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (-542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F03AtanH2 = N3.frac (111275714230660694169381763495628851362691796297421908288697842632184540783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c00b18bc90613eaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F03AtanH3 = N3.frac (13148927534269293446355583859365433774983747165469) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20ce119f1b0c592e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-542262481629833822209 : Int) * (13148927534269293446355583859365433774983747165469 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-7130170075503718873195810235003026887937841148417214592669609850101021 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH3) = N3.frac (-7130170075503718873195810235003026887937841148417214592669609850101021) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-7130170075503718873195810235003026887937841148417214592669609850101021 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111275714230660694169381763495628851362691796297421908288697842632184540783 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH3)) = N3.frac (111275714230660694169381763495628851362691796297421908288697842632184540783) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111275714230660694169381763495628851362691796297421908288697842632184540783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111275714230660694169381763495628851362691796297421908288697842632184540783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH3)) = q11EdgeS005G003082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F03AtanDown ^ 2) 2 3 q11EdgeS005G003082F03AtanH3 q11EdgeS005G003082F03AtanH2 q11EdgeS005G003082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6ca80a437a3945ff : q11EdgeS005G003082F03AtanH1 = N3.frac (224218298126751708368774874519625594183127908574832133714342131790257830026971901311147220796690833) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanH1_exact : hsum (-q11EdgeS005G003082F03AtanDown ^ 2) 1 5 = q11EdgeS005G003082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge8 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (-542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F03AtanH1 = N3.frac (224218298126751708368774874519625594183127908574832133714342131790257830026971901311147220796690833) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6ca80a437a3945ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F03AtanH2 = N3.frac (111275714230660694169381763495628851362691796297421908288697842632184540783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c00b18bc90613eaf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-542262481629833822209 : Int) * (111275714230660694169381763495628851362691796297421908288697842632184540783 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-60340644943850282702404628177377850156066272616407130097237031075241179995356441263798331649647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH2) = N3.frac (-60340644943850282702404628177377850156066272616407130097237031075241179995356441263798331649647) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-60340644943850282702404628177377850156066272616407130097237031075241179995356441263798331649647 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224218298126751708368774874519625594183127908574832133714342131790257830026971901311147220796690833 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH2)) = N3.frac (224218298126751708368774874519625594183127908574832133714342131790257830026971901311147220796690833) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224218298126751708368774874519625594183127908574832133714342131790257830026971901311147220796690833 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224218298126751708368774874519625594183127908574832133714342131790257830026971901311147220796690833 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH2)) = q11EdgeS005G003082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F03AtanDown ^ 2) 1 4 q11EdgeS005G003082F03AtanH2 q11EdgeS005G003082F03AtanH1 q11EdgeS005G003082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c0742d2704c2e77a : q11EdgeS005G003082F03AtanH0 = N3.frac (813287126426607175440045129761325838584239142482393294726914407571958727675737490931220538476172904741963875056968198303343) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanH0_exact : hsum (-q11EdgeS005G003082F03AtanDown ^ 2) 0 6 = q11EdgeS005G003082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge8 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (-542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F03AtanH0 = N3.frac (813287126426607175440045129761325838584239142482393294726914407571958727675737490931220538476172904741963875056968198303343) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0742d2704c2e77a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F03AtanH1 = N3.frac (224218298126751708368774874519625594183127908574832133714342131790257830026971901311147220796690833) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6ca80a437a3945ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-542262481629833822209 : Int) * (224218298126751708368774874519625594183127908574832133714342131790257830026971901311147220796690833 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-121585170769030301569409419622901829618182258812111814743289738345273259567485377117747807070512160345624114447262110097 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH1) = N3.frac (-121585170769030301569409419622901829618182258812111814743289738345273259567485377117747807070512160345624114447262110097) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-121585170769030301569409419622901829618182258812111814743289738345273259567485377117747807070512160345624114447262110097 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813287126426607175440045129761325838584239142482393294726914407571958727675737490931220538476172904741963875056968198303343 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH1)) = N3.frac (813287126426607175440045129761325838584239142482393294726914407571958727675737490931220538476172904741963875056968198303343) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813287126426607175440045129761325838584239142482393294726914407571958727675737490931220538476172904741963875056968198303343 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813287126426607175440045129761325838584239142482393294726914407571958727675737490931220538476172904741963875056968198303343 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082F03AtanDown ^ 2)) * q11EdgeS005G003082F03AtanH1)) = q11EdgeS005G003082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F03AtanDown ^ 2) 0 5 q11EdgeS005G003082F03AtanH1 q11EdgeS005G003082F03AtanH0 q11EdgeS005G003082F03AtanH1_exact hBridge33
theorem q11EdgeS005G003082F03AtanP0_exact : (q11EdgeS005G003082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G003082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_029813b08538b03f : q11EdgeS005G003082F03AtanP1 = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanP1_exact : (q11EdgeS005G003082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G003082F03AtanP1 = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_029813b08538b03f
  have hBridge2 : q11EdgeS005G003082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge10 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (542262481629833822209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F03AtanP0 * (q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (542262481629833822209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (542262481629833822209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F03AtanP0 * (q11EdgeS005G003082F03AtanDown ^ 2)) = q11EdgeS005G003082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F03AtanDown ^ 2) 0 q11EdgeS005G003082F03AtanP0 q11EdgeS005G003082F03AtanP1 q11EdgeS005G003082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cdfdeb54cbbaeea8 : q11EdgeS005G003082F03AtanP2 = N3.frac (294048598983345863494221124656398221639681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanP2_exact : (q11EdgeS005G003082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G003082F03AtanP2 = N3.frac (294048598983345863494221124656398221639681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cdfdeb54cbbaeea8
  have hBridge2 : q11EdgeS005G003082F03AtanP1 = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_029813b08538b03f
  have hBridge3 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge10 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (542262481629833822209 : Int) * (542262481629833822209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (294048598983345863494221124656398221639681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F03AtanP1 * (q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (294048598983345863494221124656398221639681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294048598983345863494221124656398221639681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (294048598983345863494221124656398221639681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F03AtanP1 * (q11EdgeS005G003082F03AtanDown ^ 2)) = q11EdgeS005G003082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F03AtanDown ^ 2) 1 q11EdgeS005G003082F03AtanP1 q11EdgeS005G003082F03AtanP2 q11EdgeS005G003082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_05ba8dbd60f78ba8 : q11EdgeS005G003082F03AtanP3 = N3.frac (159451523004484958632345872958763623516091250851071619413475329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanP3_exact : (q11EdgeS005G003082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G003082F03AtanP3 = N3.frac (159451523004484958632345872958763623516091250851071619413475329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_05ba8dbd60f78ba8
  have hBridge2 : q11EdgeS005G003082F03AtanP2 = N3.frac (294048598983345863494221124656398221639681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cdfdeb54cbbaeea8
  have hBridge3 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge10 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (294048598983345863494221124656398221639681 : Int) * (542262481629833822209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (159451523004484958632345872958763623516091250851071619413475329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F03AtanP2 * (q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (159451523004484958632345872958763623516091250851071619413475329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159451523004484958632345872958763623516091250851071619413475329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (159451523004484958632345872958763623516091250851071619413475329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F03AtanP2 * (q11EdgeS005G003082F03AtanDown ^ 2)) = q11EdgeS005G003082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F03AtanDown ^ 2) 2 q11EdgeS005G003082F03AtanP2 q11EdgeS005G003082F03AtanP3 q11EdgeS005G003082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0e006f249b4a871f : q11EdgeS005G003082F03AtanP4 = N3.frac (86464578564068549986119292865589623526090413950985886190993159014623782224193781761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanP4_exact : (q11EdgeS005G003082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G003082F03AtanP4 = N3.frac (86464578564068549986119292865589623526090413950985886190993159014623782224193781761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e006f249b4a871f
  have hBridge2 : q11EdgeS005G003082F03AtanP3 = N3.frac (159451523004484958632345872958763623516091250851071619413475329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_05ba8dbd60f78ba8
  have hBridge3 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge10 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159451523004484958632345872958763623516091250851071619413475329 : Int) * (542262481629833822209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (86464578564068549986119292865589623526090413950985886190993159014623782224193781761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F03AtanP3 * (q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (86464578564068549986119292865589623526090413950985886190993159014623782224193781761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86464578564068549986119292865589623526090413950985886190993159014623782224193781761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (86464578564068549986119292865589623526090413950985886190993159014623782224193781761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F03AtanP3 * (q11EdgeS005G003082F03AtanDown ^ 2)) = q11EdgeS005G003082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F03AtanDown ^ 2) 3 q11EdgeS005G003082F03AtanP3 q11EdgeS005G003082F03AtanP4 q11EdgeS005G003082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_63cbad4cbcebe1e4 : q11EdgeS005G003082F03AtanP5 = N3.frac (46886496945229545372243226938906116901684333177265492495176048144783700962446839206908409961021020930049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanP5_exact : (q11EdgeS005G003082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G003082F03AtanP5 = N3.frac (46886496945229545372243226938906116901684333177265492495176048144783700962446839206908409961021020930049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_63cbad4cbcebe1e4
  have hBridge2 : q11EdgeS005G003082F03AtanP4 = N3.frac (86464578564068549986119292865589623526090413950985886190993159014623782224193781761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e006f249b4a871f
  have hBridge3 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge10 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86464578564068549986119292865589623526090413950985886190993159014623782224193781761 : Int) * (542262481629833822209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (46886496945229545372243226938906116901684333177265492495176048144783700962446839206908409961021020930049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F03AtanP4 * (q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (46886496945229545372243226938906116901684333177265492495176048144783700962446839206908409961021020930049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46886496945229545372243226938906116901684333177265492495176048144783700962446839206908409961021020930049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (46886496945229545372243226938906116901684333177265492495176048144783700962446839206908409961021020930049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F03AtanP4 * (q11EdgeS005G003082F03AtanDown ^ 2)) = q11EdgeS005G003082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F03AtanDown ^ 2) 4 q11EdgeS005G003082F03AtanP4 q11EdgeS005G003082F03AtanP5 q11EdgeS005G003082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2f8a65c5883b016e : q11EdgeS005G003082F03AtanP6 = N3.frac (25424788188449795969059207866012605696526814125132618991131598679763391789635432661688991435886334146617896508137149691658241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanP6_exact : (q11EdgeS005G003082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G003082F03AtanP6 = N3.frac (25424788188449795969059207866012605696526814125132618991131598679763391789635432661688991435886334146617896508137149691658241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2f8a65c5883b016e
  have hBridge2 : q11EdgeS005G003082F03AtanP5 = N3.frac (46886496945229545372243226938906116901684333177265492495176048144783700962446839206908409961021020930049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_63cbad4cbcebe1e4
  have hBridge3 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23286530047 : Int) * (-23286530047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542262481629833822209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F03AtanDown ^ 2) = (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanDown) := pow_two q11EdgeS005G003082F03AtanDown
  have hBridge10 : (q11EdgeS005G003082F03AtanDown ^ 2) = N3.frac (542262481629833822209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46886496945229545372243226938906116901684333177265492495176048144783700962446839206908409961021020930049 : Int) * (542262481629833822209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (25424788188449795969059207866012605696526814125132618991131598679763391789635432661688991435886334146617896508137149691658241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F03AtanP5 * (q11EdgeS005G003082F03AtanDown ^ 2)) = N3.frac (25424788188449795969059207866012605696526814125132618991131598679763391789635432661688991435886334146617896508137149691658241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25424788188449795969059207866012605696526814125132618991131598679763391789635432661688991435886334146617896508137149691658241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (25424788188449795969059207866012605696526814125132618991131598679763391789635432661688991435886334146617896508137149691658241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F03AtanP5 * (q11EdgeS005G003082F03AtanDown ^ 2)) = q11EdgeS005G003082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F03AtanDown ^ 2) 5 q11EdgeS005G003082F03AtanP5 q11EdgeS005G003082F03AtanP6 q11EdgeS005G003082F03AtanP5_exact hBridge19
def q11EdgeS005G003082F03AtanSeries : QI := ⟨((-297640264588582839066318404685109579129395212892089490245497644231929525535938458888752348531793078546779807190897345350124305436727483210138853016485031558853 : Rat) / (4095 * 2 ^ 520)), ((-297640264575799278752401421788325901943915951332483810436925838306141644393774584674797311192531638533047880061548091606847548473177880316468373547145722872123 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G003082F03AtanShifted : QI := ⟨((299997307541759876858018380159545426256480967872207855417449442049437104717397761438040002869954374778601475541101005017435733362358540942700159852410772846501929037823594059 : Rat) / (390529632568359375 * 2 ^ 520)), ((299997307542979012175060571599652631072186281109573958116089325422685654826653952890001504628079188005985452368518179370645113069570771339670192926808637030227523619985699253 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G003082F03AtanPositive : QI := ⟨((1805582054135247981458845667297201774103216701975146638055527249729370450099228015528962672435546934856439713631286647393921179244950328242793786343974539710089287264754847307 : Rat) / (390529632568359375 * 2 ^ 520)), ((1805582054136467116782590126006976329397774021116767250018330707691892175364951246057101008141810319234947185972741110508896999437913737885155191751150104236091572007156199861 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G003082F03AtanValue : QI := ⟨((1481034986779 : Rat) / 1099511627776), ((1481034986781 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_508f14d4007aece6 : q11EdgeS005G003082F03AtanSeries.lo = N3.frac (-297640264588582839066318404685109579129395212892089490245497644231929525535938458888752348531793078546779807190897345350124305436727483210138853016485031558853) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa42d3a0d04c1645 : q11EdgeS005G003082F03AtanSeries.hi = N3.frac (-297640264575799278752401421788325901943915951332483810436925838306141644393774584674797311192531638533047880061548091606847548473177880316468373547145722872123) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanSeries_exact : atser q11EdgeS005G003082F03AtanRatio = q11EdgeS005G003082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082F03AtanRatio q11EdgeS005G003082F03AtanDown q11EdgeS005G003082F03AtanUp q11EdgeS005G003082F03AtanH0 q11EdgeS005G003082F03AtanP6 q11EdgeS005G003082F03AtanSeries
    q11EdgeS005G003082F03AtanDown_exact q11EdgeS005G003082F03AtanUp_exact q11EdgeS005G003082F03AtanH0_exact q11EdgeS005G003082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F03AtanDown = N3.frac (-23286530047) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082F03AtanUp = N3.frac (-11643265023) (549755813888) := by simp only [q11EdgeS005G003082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082F03AtanH0 = N3.frac (813287126426607175440045129761325838584239142482393294726914407571958727675737490931220538476172904741963875056968198303343) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0742d2704c2e77a
  have hBridge7 : q11EdgeS005G003082F03AtanP6 = N3.frac (25424788188449795969059207866012605696526814125132618991131598679763391789635432661688991435886334146617896508137149691658241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2f8a65c5883b016e
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-23286530047 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-23286530047 : Int) * (813287126426607175440045129761325838584239142482393294726914407571958727675737490931220538476172904741963875056968198303343 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-18938635106371475731150411361223128078749356732049765626129619011521621226664951555454257079608919939841010558302643786514251190047121 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanH0) = N3.frac (-18938635106371475731150411361223128078749356732049765626129619011521621226664951555454257079608919939841010558302643786514251190047121) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G003082F03AtanDown) = N3.frac (23286530047) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-23286530047) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (23286530047 : Int) * (25424788188449795969059207866012605696526814125132618991131598679763391789635432661688991435886334146617896508137149691658241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (592055094088946872184516726293921292632935020666084749996788799187455753759978605852265884840892794181899750464672116291736414301667327 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G003082F03AtanDown) * q11EdgeS005G003082F03AtanP6) = N3.frac (592055094088946872184516726293921292632935020666084749996788799187455753759978605852265884840892794181899750464672116291736414301667327) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (592055094088946872184516726293921292632935020666084749996788799187455753759978605852265884840892794181899750464672116291736414301667327 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (592055094088946872184516726293921292632935020666084749996788799187455753759978605852265884840892794181899750464672116291736414301667327 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G003082F03AtanDown) * q11EdgeS005G003082F03AtanP6) / (13 : Rat)) = N3.frac (592055094088946872184516726293921292632935020666084749996788799187455753759978605852265884840892794181899750464672116291736414301667327) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-18938635106371475731150411361223128078749356732049765626129619011521621226664951555454257079608919939841010558302643786514251190047121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (592055094088946872184516726293921292632935020666084749996788799187455753759978605852265884840892794181899750464672116291736414301667327 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-297640264588582839066318404685109579129395212892089490245497644231929525535938458888752348531793078546779807190897345350124305436727483210138853016485031558853 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanH0) - (((-q11EdgeS005G003082F03AtanDown) * q11EdgeS005G003082F03AtanP6) / (13 : Rat))) = N3.frac (-297640264588582839066318404685109579129395212892089490245497644231929525535938458888752348531793078546779807190897345350124305436727483210138853016485031558853) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-18938635106371475731150411361223128078749356732049765626129619011521621226664951555454257079608919939841010558302643786514251190047121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (592055094088946872184516726293921292632935020666084749996788799187455753759978605852265884840892794181899750464672116291736414301667327 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-297640264588582839065945409975833542599918967354524319831138895168909892143440481945264251406924292025092879683447582889789708593934739776875059075474981142843 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanH0) + (((-q11EdgeS005G003082F03AtanDown) * q11EdgeS005G003082F03AtanP6) / (13 : Rat))) = N3.frac (-297640264588582839065945409975833542599918967354524319831138895168909892143440481945264251406924292025092879683447582889789708593934739776875059075474981142843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-11643265023 : Int) * 1099511627776 - (-23286530047 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G003082F03AtanUp - q11EdgeS005G003082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-297640264588582839065945409975833542599918967354524319831138895168909892143440481945264251406924292025092879683447582889789708593934739776875059075474981142843 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-297640264575799278752401421788325901943915951332483810436925838306141644393774584674797311192531638533047880061548091606847548473177880316468373547145722872123 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanH0) + (((-q11EdgeS005G003082F03AtanDown) * q11EdgeS005G003082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G003082F03AtanUp - q11EdgeS005G003082F03AtanDown)) = N3.frac (-297640264575799278752401421788325901943915951332483810436925838306141644393774584674797311192531638533047880061548091606847548473177880316468373547145722872123) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G003082F03AtanSeries.lo = N3.frac (-297640264588582839066318404685109579129395212892089490245497644231929525535938458888752348531793078546779807190897345350124305436727483210138853016485031558853) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_508f14d4007aece6
  have hBridge53 : q11EdgeS005G003082F03AtanSeries.hi = N3.frac (-297640264575799278752401421788325901943915951332483810436925838306141644393774584674797311192531638533047880061548091606847548473177880316468373547145722872123) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa42d3a0d04c1645
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-297640264588582839066318404685109579129395212892089490245497644231929525535938458888752348531793078546779807190897345350124305436727483210138853016485031558853 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-297640264588582839066318404685109579129395212892089490245497644231929525535938458888752348531793078546779807190897345350124305436727483210138853016485031558853 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanH0) - (((-q11EdgeS005G003082F03AtanDown) * q11EdgeS005G003082F03AtanP6) / (13 : Rat))) = q11EdgeS005G003082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-297640264575799278752401421788325901943915951332483810436925838306141644393774584674797311192531638533047880061548091606847548473177880316468373547145722872123 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-297640264575799278752401421788325901943915951332483810436925838306141644393774584674797311192531638533047880061548091606847548473177880316468373547145722872123 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G003082F03AtanDown * q11EdgeS005G003082F03AtanH0) + (((-q11EdgeS005G003082F03AtanDown) * q11EdgeS005G003082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G003082F03AtanUp - q11EdgeS005G003082F03AtanDown)) = q11EdgeS005G003082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_68a63d42b101ffdd : q11EdgeS005G003082F03AtanShifted.lo = N3.frac (299997307541759876858018380159545426256480967872207855417449442049437104717397761438040002869954374778601475541101005017435733362358540942700159852410772846501929037823594059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7e78660ff4ce686 : q11EdgeS005G003082F03AtanShifted.hi = N3.frac (299997307542979012175060571599652631072186281109573958116089325422685654826653952890001504628079188005985452368518179370645113069570771339670192926808637030227523619985699253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanShifted_exact : atanS q11EdgeS005G003082F03AtanReduced = q11EdgeS005G003082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082F03AtanReduced q11EdgeS005G003082F03AtanRatio q11EdgeS005G003082F03AtanIndex q11EdgeS005G003082F03AtanSeries q11EdgeS005G003082F03AtanShifted
    q11EdgeS005G003082F03AtanIndex_exact q11EdgeS005G003082F03AtanRatio_exact q11EdgeS005G003082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082F03AtanSeries.lo = N3.frac (-297640264588582839066318404685109579129395212892089490245497644231929525535938458888752348531793078546779807190897345350124305436727483210138853016485031558853) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_508f14d4007aece6
  have hBridge9 : q11EdgeS005G003082F03AtanSeries.hi = N3.frac (-297640264575799278752401421788325901943915951332483810436925838306141644393774584674797311192531638533047880061548091606847548473177880316468373547145722872123) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa42d3a0d04c1645
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-297640264588582839066318404685109579129395212892089490245497644231929525535938458888752348531793078546779807190897345350124305436727483210138853016485031558853 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (299997307541759876858018380159545426256480967872207855417449442049437104717397761438040002869954374778601475541101005017435733362358540942700159852410772846501929037823594059 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G003082F03AtanSeries.lo) = N3.frac (299997307541759876858018380159545426256480967872207855417449442049437104717397761438040002869954374778601475541101005017435733362358540942700159852410772846501929037823594059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-297640264575799278752401421788325901943915951332483810436925838306141644393774584674797311192531638533047880061548091606847548473177880316468373547145722872123 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (299997307542979012175060571599652631072186281109573958116089325422685654826653952890001504628079188005985452368518179370645113069570771339670192926808637030227523619985699253 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G003082F03AtanSeries.hi) = N3.frac (299997307542979012175060571599652631072186281109573958116089325422685654826653952890001504628079188005985452368518179370645113069570771339670192926808637030227523619985699253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082F03AtanShifted.lo = N3.frac (299997307541759876858018380159545426256480967872207855417449442049437104717397761438040002869954374778601475541101005017435733362358540942700159852410772846501929037823594059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68a63d42b101ffdd
  have hBridge21 : q11EdgeS005G003082F03AtanShifted.hi = N3.frac (299997307542979012175060571599652631072186281109573958116089325422685654826653952890001504628079188005985452368518179370645113069570771339670192926808637030227523619985699253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7e78660ff4ce686
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (299997307541759876858018380159545426256480967872207855417449442049437104717397761438040002869954374778601475541101005017435733362358540942700159852410772846501929037823594059 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (299997307541759876858018380159545426256480967872207855417449442049437104717397761438040002869954374778601475541101005017435733362358540942700159852410772846501929037823594059 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G003082F03AtanSeries.lo) = q11EdgeS005G003082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (299997307542979012175060571599652631072186281109573958116089325422685654826653952890001504628079188005985452368518179370645113069570771339670192926808637030227523619985699253 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (299997307542979012175060571599652631072186281109573958116089325422685654826653952890001504628079188005985452368518179370645113069570771339670192926808637030227523619985699253 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G003082F03AtanSeries.hi) = q11EdgeS005G003082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6a60c87fdc25e31b : q11EdgeS005G003082F03AtanPositive.lo = N3.frac (1805582054135247981458845667297201774103216701975146638055527249729370450099228015528962672435546934856439713631286647393921179244950328242793786343974539710089287264754847307) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e070e26488583a0 : q11EdgeS005G003082F03AtanPositive.hi = N3.frac (1805582054136467116782590126006976329397774021116767250018330707691892175364951246057101008141810319234947185972741110508896999437913737885155191751150104236091572007156199861) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F03AtanPositive_exact : atanP q11EdgeS005G003082F03AtanMagnitude = q11EdgeS005G003082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082F03AtanMagnitude q11EdgeS005G003082F03AtanReduced q11EdgeS005G003082F03AtanShifted q11EdgeS005G003082F03AtanPositive
    q11EdgeS005G003082F03AtanReduced_exact q11EdgeS005G003082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F03AtanMagnitude = N3.frac (40260619479223709305149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9163955391050000000000 < (40260619479223709305149 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G003082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G003082F03AtanShifted.lo = N3.frac (299997307541759876858018380159545426256480967872207855417449442049437104717397761438040002869954374778601475541101005017435733362358540942700159852410772846501929037823594059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68a63d42b101ffdd
  have hBridge24 : q11EdgeS005G003082F03AtanShifted.hi = N3.frac (299997307542979012175060571599652631072186281109573958116089325422685654826653952890001504628079188005985452368518179370645113069570771339670192926808637030227523619985699253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7e78660ff4ce686
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (299997307542979012175060571599652631072186281109573958116089325422685654826653952890001504628079188005985452368518179370645113069570771339670192926808637030227523619985699253 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1805582054135247981458845667297201774103216701975146638055527249729370450099228015528962672435546934856439713631286647393921179244950328242793786343974539710089287264754847307 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082F03AtanShifted.hi) = N3.frac (1805582054135247981458845667297201774103216701975146638055527249729370450099228015528962672435546934856439713631286647393921179244950328242793786343974539710089287264754847307) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (299997307541759876858018380159545426256480967872207855417449442049437104717397761438040002869954374778601475541101005017435733362358540942700159852410772846501929037823594059 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1805582054136467116782590126006976329397774021116767250018330707691892175364951246057101008141810319234947185972741110508896999437913737885155191751150104236091572007156199861 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082F03AtanShifted.lo) = N3.frac (1805582054136467116782590126006976329397774021116767250018330707691892175364951246057101008141810319234947185972741110508896999437913737885155191751150104236091572007156199861) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G003082F03AtanPositive.lo = N3.frac (1805582054135247981458845667297201774103216701975146638055527249729370450099228015528962672435546934856439713631286647393921179244950328242793786343974539710089287264754847307) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a60c87fdc25e31b
  have hBridge46 : q11EdgeS005G003082F03AtanPositive.hi = N3.frac (1805582054136467116782590126006976329397774021116767250018330707691892175364951246057101008141810319234947185972741110508896999437913737885155191751150104236091572007156199861) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e070e26488583a0
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1805582054135247981458845667297201774103216701975146638055527249729370450099228015528962672435546934856439713631286647393921179244950328242793786343974539710089287264754847307 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1805582054135247981458845667297201774103216701975146638055527249729370450099228015528962672435546934856439713631286647393921179244950328242793786343974539710089287264754847307 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082F03AtanShifted.hi) = q11EdgeS005G003082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1805582054136467116782590126006976329397774021116767250018330707691892175364951246057101008141810319234947185972741110508896999437913737885155191751150104236091572007156199861 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1805582054136467116782590126006976329397774021116767250018330707691892175364951246057101008141810319234947185972741110508896999437913737885155191751150104236091572007156199861 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082F03AtanShifted.lo) = q11EdgeS005G003082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G003082F03AtanValue_exact : atanI q11EdgeS005G003082F03AtanArgument = q11EdgeS005G003082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082F03AtanArgument q11EdgeS005G003082F03AtanMagnitude q11EdgeS005G003082F03AtanPositive q11EdgeS005G003082F03AtanValue
    q11EdgeS005G003082F03AtanMagnitude_exact q11EdgeS005G003082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F03AtanArgument = N3.frac (40260619479223709305149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9163955391050000000000 ≤ (40260619479223709305149 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082F03AtanPositive.lo = N3.frac (1805582054135247981458845667297201774103216701975146638055527249729370450099228015528962672435546934856439713631286647393921179244950328242793786343974539710089287264754847307) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a60c87fdc25e31b
  have hBridge10 : q11EdgeS005G003082F03AtanPositive.hi = N3.frac (1805582054136467116782590126006976329397774021116767250018330707691892175364951246057101008141810319234947185972741110508896999437913737885155191751150104236091572007156199861) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e070e26488583a0
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1481034986779 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1805582054135247981458845667297201774103216701975146638055527249729370450099228015528962672435546934856439713631286647393921179244950328242793786343974539710089287264754847307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1158491316325690102869839433816296562848289689224178916897831014818556782404555716654942749698369310669659240969960167839239080543384518999184947238492682770268836105899999232 rfl
  have hInt13 : (1805582054135247981458845667297201774103216701975146638055527249729370450099228015528962672435546934856439713631286647393921179244950328242793786343974539710089287264754847307 : Int) * 1099511627776 < ((1481034986779 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 181962137607779992900561747034605289984425228630456114395576800416810007223158513569756353109088441683628856180275681239035386012155549456153084809356789229731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS005G003082F03AtanPositive.lo) = N3.frac (1481034986779) 1099511627776 := root129_rdn_cert (1481034986779 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1481034986781 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1805582054136467116782590126006976329397774021116767250018330707691892175364951246057101008141810319234947185972741110508896999437913737885155191751150104236091572007156199861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1158491326681710546543680306870631832753576901224832314338273748262405328667519149731440003490432581848265966746939822006853571067727314266499937787137185783028829858494939135 rfl
  have hInt17 : (1805582054136467116782590126006976329397774021116767250018330707691892175364951246057101008141810319234947185972741110508896999437913737885155191751150104236091572007156199861 : Int) * 1099511627776 ≤ (1481034986781 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 181962127251759549226720873980270020079138016629802716955134066972961460960195080493259099317025170505022130403296027071420895487812754188838094260712286216971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS005G003082F03AtanPositive.hi) = N3.frac (1481034986781) 1099511627776 := root129_rup_cert (1481034986781 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082F03AtanValue.lo = N3.frac (1481034986779) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082F03AtanValue.hi = N3.frac (1481034986781) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1481034986779 : Int) * 1099511627776 = (1481034986779 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082F03AtanPositive.lo) = q11EdgeS005G003082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1481034986781 : Int) * 1099511627776 = (1481034986781 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082F03AtanPositive.hi) = q11EdgeS005G003082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082F03 : EV := ⟨⟨((4979740018539 : Rat) / 1099511627776), ((4979740018557 : Rat) / 1099511627776)⟩, ⟨((1776984922881 : Rat) / 1099511627776), ((444246230721 : Rat) / 274877906944)⟩, ⟨((1481034986779 : Rat) / 1099511627776), ((1481034986781 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G003082F03AtU_exact : edge q11EdgeS005G003082F03U q11EdgeS005G003082Y = q11EdgeS005G003082F03 := by
  refine q11Edge082_exact q11EdgeS005G003082F03U q11EdgeS005G003082Y q11EdgeS005G003082F03LogArgument q11EdgeS005G003082F03AtanArgument q11EdgeS005G003082F03LogValue q11EdgeS005G003082F03AtanValue q11EdgeS005G003082F03
    q11EdgeS005G003082F03LogArgument_exact q11EdgeS005G003082F03AtanArgument_exact q11EdgeS005G003082F03LogValue_exact q11EdgeS005G003082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F03U = N3.frac (40260619479223709305149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (8202764188675058005000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 8202764188675058005000 ≤ (40260619479223709305149 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082F03LogValue.lo = N3.frac (1776984922881) (549755813888) := by simp only [q11EdgeS005G003082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082F03LogValue.hi = N3.frac (444246230721) (137438953472) := by simp only [q11EdgeS005G003082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1776984922881 : Int) * (1099511627776 : Int) = (1776984922881 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.lo) = N3.frac (1776984922881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (444246230721 : Int) * (274877906944 : Int) = (444246230721 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.hi) = N3.frac (444246230721) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082F03AtanValue.lo = N3.frac (1481034986779) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082F03AtanValue.hi = N3.frac (1481034986781) (1099511627776) := by simp only [q11EdgeS005G003082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1776984922881 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (677473295105 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.lo) - (1 : Rat)) = N3.frac (677473295105) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1803806921070558602361753829376000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (40260619479223709305149 : Int) * (677473295105 : Int) * (1803806921070558602361753829376000 : Int) = (5455098908311647086079988594599129 : Int) * 8202764188675058005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.lo) - (1 : Rat))) = N3.frac (5455098908311647086079988594599129) (1803806921070558602361753829376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (1481034986779 : Int) * (14092241570863739080951201792 : Int) = (21206466486604816445199921875 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082F03AtanValue.lo) = N3.frac (21206466486604816445199921875) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1803806921070558602361753829376000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1803806921070558602361753829376000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5455098908311647086079988594599129 : Int) * 14092241570863739080951201792 + (21206466486604816445199921875 : Int) * 1803806921070558602361753829376000) * (1803806921070558602361753829376000 : Int) = (8169526618597063591065578594599129 : Int) * 1803806921070558602361753829376000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F03AtanValue.lo)) = N3.frac (8169526618597063591065578594599129) (1803806921070558602361753829376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((444246230721 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (169368323777 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.hi) - (1 : Rat)) = N3.frac (169368323777) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (40260619479223709305149 : Int) * (169368323777 : Int) * (2254758651338198252952192286720000 : Int) = (6818873635419754322209403525227773 : Int) * 8202764188675058005000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.hi) - (1 : Rat))) = N3.frac (6818873635419754322209403525227773) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (1481034986781 : Int) * (14092241570863739080951201792 : Int) = (21206466486633453805796953125 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082F03AtanValue.hi) = N3.frac (21206466486633453805796953125) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((6818873635419754322209403525227773 : Int) * 14092241570863739080951201792 + (21206466486633453805796953125 : Int) * 2254758651338198252952192286720000) * (2254758651338198252952192286720000 : Int) = (10211908273281106931136916025227773 : Int) * 2254758651338198252952192286720000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F03AtanValue.hi)) = N3.frac (10211908273281106931136916025227773) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1803806921070558602361753829376000 : Nat) := by decide +kernel
  have hInt79 : (4979740018539 : Int) * 1803806921070558602361753829376000 ≤ (8169526618597063591065578594599129 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8169526618597063591065578594599129 : Int) * 1099511627776 < ((4979740018539 : Int)+1) * 1803806921070558602361753829376000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F03AtanValue.lo))) = N3.frac (4979740018539) 1099511627776 := root129_rdn_cert (4979740018539 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2254758651338198252952192286720000 : Nat) := by decide +kernel
  have hInt83 : ((4979740018557 : Int)-1) * 2254758651338198252952192286720000 < (10211908273281106931136916025227773 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10211908273281106931136916025227773 : Int) * 1099511627776 ≤ (4979740018557 : Int) * 2254758651338198252952192286720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F03AtanValue.hi))) = N3.frac (4979740018557) 1099511627776 := root129_rup_cert (4979740018557 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082F03.g.lo = N3.frac (4979740018539) (1099511627776) := by simp only [q11EdgeS005G003082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4979740018539 : Int) * 1099511627776 = (4979740018539 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F03AtanValue.lo))) = q11EdgeS005G003082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082F03.g.hi = N3.frac (4979740018557) (1099511627776) := by simp only [q11EdgeS005G003082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4979740018557 : Int) * 1099511627776 = (4979740018557 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F03AtanValue.hi))) = q11EdgeS005G003082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082F03.l.lo = N3.frac (1776984922881) (1099511627776) := by simp only [q11EdgeS005G003082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1776984922881 : Int) * 1099511627776 = (1776984922881 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.lo) = q11EdgeS005G003082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082F03.l.hi = N3.frac (444246230721) (274877906944) := by simp only [q11EdgeS005G003082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (444246230721 : Int) * 274877906944 = (444246230721 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F03LogValue.hi) = q11EdgeS005G003082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082F03.a.lo = N3.frac (1481034986779) (1099511627776) := by simp only [q11EdgeS005G003082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1481034986779 : Int) * 1099511627776 = (1481034986779 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082F03AtanValue.lo = q11EdgeS005G003082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082F03.a.hi = N3.frac (1481034986781) (1099511627776) := by simp only [q11EdgeS005G003082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1481034986781 : Int) * 1099511627776 = (1481034986781 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082F03AtanValue.hi = q11EdgeS005G003082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082F03_exact : edge (q11EdgeS005G003082X + frequencyEdge 3) q11EdgeS005G003082Y = q11EdgeS005G003082F03 := by
  rw [q11EdgeS005G003082F03U_exact]
  exact q11EdgeS005G003082F03AtU_exact

end Li2Lean.P0.Q11Data
end
