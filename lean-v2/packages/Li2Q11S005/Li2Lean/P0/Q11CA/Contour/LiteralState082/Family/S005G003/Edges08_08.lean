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

def q11EdgeS005G003082P08U : Rat := ((1297489583017183781399 : Rat) / 8202764188675058005000)
def q11EdgeS005G003082P08LogArgument : Rat := ((85661557627192463863826298615577168618397201 : Rat) / 67285340335009982600929153190114580025000000)
def q11EdgeS005G003082P08AtanArgument : Rat := ((1297489583017183781399 : Rat) / 9163955391050000000000)
theorem q11EdgeS005G003082P08U_exact : q11EdgeS005G003082X - pinnedEdge 8 = q11EdgeS005G003082P08U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 32 - (40 : Int) * 8202764188675058005000) * (8202764188675058005000 : Int) = (1297489583017183781399 : Int) * 8202764188675058005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X - pinnedEdge 8) = N3.frac (1297489583017183781399) (8202764188675058005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082P08U = N3.frac (1297489583017183781399) (8202764188675058005000) := by simp only [q11EdgeS005G003082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1297489583017183781399 : Int) * 8202764188675058005000 = (1297489583017183781399 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X - pinnedEdge 8) = q11EdgeS005G003082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082P08LogArgument_exact : q11EdgeS005G003082P08U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082P08LogArgument := by
  have hBridge1 : q11EdgeS005G003082P08U = N3.frac (1297489583017183781399) (8202764188675058005000) := by simp only [q11EdgeS005G003082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1297489583017183781399 : Int) * (1297489583017183781399 : Int) * (67285340335009982600929153190114580025000000 : Int) = (1683479218038105443723798615577168618397201 : Int) * 8202764188675058005000 * 8202764188675058005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P08U * q11EdgeS005G003082P08U) = N3.frac (1683479218038105443723798615577168618397201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08U ^ 2) = (q11EdgeS005G003082P08U * q11EdgeS005G003082P08U) := pow_two q11EdgeS005G003082P08U
  have hBridge8 : (q11EdgeS005G003082P08U ^ 2) = N3.frac (1683479218038105443723798615577168618397201) (67285340335009982600929153190114580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1683479218038105443723798615577168618397201 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 67285340335009982600929153190114580025000000) * (67285340335009982600929153190114580025000000 : Int) = (85661557627192463863826298615577168618397201 : Int) * 67285340335009982600929153190114580025000000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082P08U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (85661557627192463863826298615577168618397201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082P08LogArgument = N3.frac (85661557627192463863826298615577168618397201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (85661557627192463863826298615577168618397201 : Int) * 67285340335009982600929153190114580025000000 = (85661557627192463863826298615577168618397201 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082P08U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082P08AtanArgument_exact : q11EdgeS005G003082P08U / q11EdgeS005G003082Y = q11EdgeS005G003082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G003082P08U = N3.frac (1297489583017183781399) (8202764188675058005000) := by simp only [q11EdgeS005G003082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1297489583017183781399 : Int) * 1640552837735011601 * (9163955391050000000000 : Int) = (1297489583017183781399 : Int) * 8202764188675058005000 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P08U / q11EdgeS005G003082Y) = N3.frac (1297489583017183781399) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082P08AtanArgument = N3.frac (1297489583017183781399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1297489583017183781399 : Int) * 9163955391050000000000 = (1297489583017183781399 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P08U / q11EdgeS005G003082Y) = q11EdgeS005G003082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082P08LogK : Int := 0
def q11EdgeS005G003082P08LogDown : Rat := ((1399797908363 : Rat) / 1099511627776)
def q11EdgeS005G003082P08LogUp : Rat := ((349949477091 : Rat) / 274877906944)
def q11EdgeS005G003082P08LogY : Rat := ((300286280587 : Rat) / 2499309536139)
theorem q11EdgeS005G003082P08LogK_exact : logRed q11EdgeS005G003082P08LogArgument = q11EdgeS005G003082P08LogK := by
  have hBridge1 : q11EdgeS005G003082P08LogArgument = N3.frac (85661557627192463863826298615577168618397201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (67285340335009982600929153190114580025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-22254548992961745957128922510401399398557199 : Int) * 85661557627192463863826298615577168618397201 + (28332461744803743267580095127016088471277092 : Int) * 67285340335009982600929153190114580025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082P08LogArgument.num = (85661557627192463863826298615577168618397201 : Int) ∧ q11EdgeS005G003082P08LogArgument.den = (67285340335009982600929153190114580025000000 : Nat) := N3.canonical hInt2 (-22254548992961745957128922510401399398557199) (28332461744803743267580095127016088471277092) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 85661557627192463863826298615577168618397201 := by decide +kernel
  have hInt6 : (85661557627192463863826298615577168618397201 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 85661557627192463863826298615577168618397201 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 67285340335009982600929153190114580025000000 := by decide +kernel
  have hInt9 : (67285340335009982600929153190114580025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 67285340335009982600929153190114580025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (85661557627192463863826298615577168618397201 : Int) * 1 * (67285340335009982600929153190114580025000000 : Int) = (85661557627192463863826298615577168618397201 : Int) * 67285340335009982600929153190114580025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P08LogArgument / pow2z (0 : Int)) = N3.frac (85661557627192463863826298615577168618397201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (85661557627192463863826298615577168618397201 : Int) * 3 ≤ (4 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 67285340335009982600929153190114580025000000 ≤ (85661557627192463863826298615577168618397201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 145 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 85661557627192463863826298615577168618397201 : Int) - (Nat.log2 67285340335009982600929153190114580025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G003082P08LogDown_exact : rdn (q11EdgeS005G003082P08LogArgument / pow2z q11EdgeS005G003082P08LogK) = q11EdgeS005G003082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G003082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P08LogArgument = N3.frac (85661557627192463863826298615577168618397201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (85661557627192463863826298615577168618397201 : Int) * 1 * (67285340335009982600929153190114580025000000 : Int) = (85661557627192463863826298615577168618397201 : Int) * 67285340335009982600929153190114580025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P08LogArgument / pow2z q11EdgeS005G003082P08LogK) = N3.frac (85661557627192463863826298615577168618397201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (67285340335009982600929153190114580025000000 : Nat) := by decide +kernel
  have hInt17 : (1399797908363 : Int) * 67285340335009982600929153190114580025000000 ≤ (85661557627192463863826298615577168618397201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (85661557627192463863826298615577168618397201 : Int) * 1099511627776 < ((1399797908363 : Int)+1) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082P08LogArgument / pow2z q11EdgeS005G003082P08LogK)) = N3.frac (1399797908363) 1099511627776 := root129_rdn_cert (1399797908363 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P08LogDown = N3.frac (1399797908363) (1099511627776) := by simp only [q11EdgeS005G003082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1399797908363 : Int) * 1099511627776 = (1399797908363 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082P08LogArgument / pow2z q11EdgeS005G003082P08LogK)) = q11EdgeS005G003082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P08LogUp_exact : rup (q11EdgeS005G003082P08LogArgument / pow2z q11EdgeS005G003082P08LogK) = q11EdgeS005G003082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G003082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P08LogArgument = N3.frac (85661557627192463863826298615577168618397201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (85661557627192463863826298615577168618397201 : Int) * 1 * (67285340335009982600929153190114580025000000 : Int) = (85661557627192463863826298615577168618397201 : Int) * 67285340335009982600929153190114580025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P08LogArgument / pow2z q11EdgeS005G003082P08LogK) = N3.frac (85661557627192463863826298615577168618397201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (67285340335009982600929153190114580025000000 : Nat) := by decide +kernel
  have hInt17 : ((1399797908364 : Int)-1) * 67285340335009982600929153190114580025000000 < (85661557627192463863826298615577168618397201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (85661557627192463863826298615577168618397201 : Int) * 1099511627776 ≤ (1399797908364 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082P08LogArgument / pow2z q11EdgeS005G003082P08LogK)) = N3.frac (1399797908364) 1099511627776 := root129_rup_cert (1399797908364 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P08LogUp = N3.frac (349949477091) (274877906944) := by simp only [q11EdgeS005G003082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1399797908364 : Int) * 274877906944 = (349949477091 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082P08LogArgument / pow2z q11EdgeS005G003082P08LogK)) = q11EdgeS005G003082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P08LogY_exact : logCoordinate q11EdgeS005G003082P08LogDown = q11EdgeS005G003082P08LogY := by
  have hBridge1 : q11EdgeS005G003082P08LogDown = N3.frac (1399797908363) (1099511627776) := by simp only [q11EdgeS005G003082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1399797908363 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (300286280587 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082P08LogDown - (1 : Rat)) = N3.frac (300286280587) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1399797908363 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2499309536139 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P08LogDown + (1 : Rat)) = N3.frac (2499309536139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (300286280587 : Int) * 1099511627776 * (2499309536139 : Int) = (300286280587 : Int) * 1099511627776 * (2499309536139 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082P08LogDown - (1 : Rat)) / (q11EdgeS005G003082P08LogDown + (1 : Rat))) = N3.frac (300286280587) (2499309536139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082P08LogDown = ((q11EdgeS005G003082P08LogDown - (1 : Rat)) / (q11EdgeS005G003082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082P08LogDown = N3.frac (300286280587) (2499309536139) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (300286280587 : Int) * 2499309536139 = (300286280587 : Int) * 2499309536139 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082P08LogDown = q11EdgeS005G003082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082P08LogH0 : Rat := ((3679290923780565174625635375810733551535678545995066091138215915091644117838205864720280672068139745954142394762695629286457132 : Rat) / 3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385)
def q11EdgeS005G003082P08LogH1 : Rat := ((197098846435328704371215116124783270070972800063463024953051811746780607555840283008551311292406229163 : Rat) / 586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185)
def q11EdgeS005G003082P08LogH2 : Rat := ((18963410855937013668128129296129643889875109221105207045109392837015038866272 : Rat) / 93838489193928442231127581266491730928636515007882021202940072188703647906985)
def q11EdgeS005G003082P08LogH3 : Rat := ((434088945676832073803804114010569527864800527664775 : Rat) / 3004491019003233992021094741759072321892899073652157)
def q11EdgeS005G003082P08LogH4 : Rat := ((7724841820507527472764628 : Rat) / 68712029731788776817300531)
def q11EdgeS005G003082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P08LogP1 : Rat := ((90171850308774493064569 : Rat) / 6246548157435343347027321)
def q11EdgeS005G003082P08LogP2 : Rat := ((8130962588108034640230399932581569481203155761 : Rat) / 39019363883158883013260970672195744440167520437041)
def q11EdgeS005G003082P08LogP3 : Rat := ((733183941361123334643693936775882227078773771757164659934610737332009 : Rat) / 243736335568645304496435276016861638775679259760732522605039148542087397161)
def q11EdgeS005G003082P08LogP4 : Rat := ((66112552609212508979854514587686639367568889828462470097190309872506524246015132345227489121 : Rat) / 1522510757846363865907539902012296611612415498918093868024178180856979142911406354700906407644835681)
def q11EdgeS005G003082P08LogP5 : Rat := ((5961491197408888894969335310160458939950789064285906800914241864398769315434617392977404889161913853398784398053849 : Rat) / 9510436769100692424942077580898040111263423972804040731038972114283538994487622179698471700999383346173022533594828862640601)
def q11EdgeS005G003082P08LogP6 : Rat := ((537558691869831140492660765550473687465470028358802156734526658849709851283309432506594803148652487255446378204833558876143521471495976081 : Rat) / 59407401276431270189197791807970101214868274508194085495504800028988045985938867615907407778244117545842983646548276239940438217516863816787750859921)
theorem q11EdgeS005G003082P08LogH6_exact : hsum (q11EdgeS005G003082P08LogY ^ 2) 6 0 = q11EdgeS005G003082P08LogH6 := by
  have hBridge1 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge8 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082P08LogH5_exact : hsum (q11EdgeS005G003082P08LogY ^ 2) 5 1 = q11EdgeS005G003082P08LogH5 := by
  have hBridge1 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge8 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (90171850308774493064569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6246548157435343347027321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH6)) = q11EdgeS005G003082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P08LogY ^ 2) 5 0 q11EdgeS005G003082P08LogH6 q11EdgeS005G003082P08LogH5 q11EdgeS005G003082P08LogH6_exact hBridge32
theorem q11EdgeS005G003082P08LogH4_exact : hsum (q11EdgeS005G003082P08LogY ^ 2) 4 2 = q11EdgeS005G003082P08LogH4 := by
  have hBridge1 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge8 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P08LogH4 = N3.frac (7724841820507527472764628) (68712029731788776817300531) := by simp only [q11EdgeS005G003082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68712029731788776817300531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (90171850308774493064569 : Int) * (1 : Int) * (68712029731788776817300531 : Int) = (90171850308774493064569 : Int) * 6246548157435343347027321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH5) = N3.frac (90171850308774493064569) (68712029731788776817300531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68712029731788776817300531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68712029731788776817300531 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68712029731788776817300531 + (90171850308774493064569 : Int) * 9) * (68712029731788776817300531 : Int) = (7724841820507527472764628 : Int) * 9 * 68712029731788776817300531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH5)) = N3.frac (7724841820507527472764628) (68712029731788776817300531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68712029731788776817300531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68712029731788776817300531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7724841820507527472764628 : Int) * 68712029731788776817300531 = (7724841820507527472764628 : Int) * 68712029731788776817300531 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH5)) = q11EdgeS005G003082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P08LogY ^ 2) 4 1 q11EdgeS005G003082P08LogH5 q11EdgeS005G003082P08LogH4 q11EdgeS005G003082P08LogH5_exact hBridge32
theorem q11EdgeS005G003082P08LogH3_exact : hsum (q11EdgeS005G003082P08LogY ^ 2) 3 3 = q11EdgeS005G003082P08LogH3 := by
  have hBridge1 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge8 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P08LogH3 = N3.frac (434088945676832073803804114010569527864800527664775) (3004491019003233992021094741759072321892899073652157) := by simp only [q11EdgeS005G003082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P08LogH4 = N3.frac (7724841820507527472764628) (68712029731788776817300531) := by simp only [q11EdgeS005G003082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68712029731788776817300531 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (429213002714747713145870677394153188841842724807451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (90171850308774493064569 : Int) * (7724841820507527472764628 : Int) * (429213002714747713145870677394153188841842724807451 : Int) = (696563280297765808276205230916619860422543265332 : Int) * 6246548157435343347027321 * 68712029731788776817300531 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH4) = N3.frac (696563280297765808276205230916619860422543265332) (429213002714747713145870677394153188841842724807451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (429213002714747713145870677394153188841842724807451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3004491019003233992021094741759072321892899073652157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 429213002714747713145870677394153188841842724807451 + (696563280297765808276205230916619860422543265332 : Int) * 7) * (3004491019003233992021094741759072321892899073652157 : Int) = (434088945676832073803804114010569527864800527664775 : Int) * 7 * 429213002714747713145870677394153188841842724807451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH4)) = N3.frac (434088945676832073803804114010569527864800527664775) (3004491019003233992021094741759072321892899073652157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3004491019003233992021094741759072321892899073652157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3004491019003233992021094741759072321892899073652157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (434088945676832073803804114010569527864800527664775 : Int) * 3004491019003233992021094741759072321892899073652157 = (434088945676832073803804114010569527864800527664775 : Int) * 3004491019003233992021094741759072321892899073652157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH4)) = q11EdgeS005G003082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P08LogY ^ 2) 3 2 q11EdgeS005G003082P08LogH4 q11EdgeS005G003082P08LogH3 q11EdgeS005G003082P08LogH4_exact hBridge32
theorem q11EdgeS005G003082P08LogH2_exact : hsum (q11EdgeS005G003082P08LogY ^ 2) 2 4 = q11EdgeS005G003082P08LogH2 := by
  have hBridge1 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge8 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P08LogH2 = N3.frac (18963410855937013668128129296129643889875109221105207045109392837015038866272) (93838489193928442231127581266491730928636515007882021202940072188703647906985) := by simp only [q11EdgeS005G003082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P08LogH3 = N3.frac (434088945676832073803804114010569527864800527664775) (3004491019003233992021094741759072321892899073652157) := by simp only [q11EdgeS005G003082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3004491019003233992021094741759072321892899073652157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18767697838785688446225516253298346185727303001576404240588014437740729581397 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (90171850308774493064569 : Int) * (434088945676832073803804114010569527864800527664775 : Int) * (18767697838785688446225516253298346185727303001576404240588014437740729581397 : Int) = (39142603430265044380522608566259540829561243905760560904275679854861856975 : Int) * 6246548157435343347027321 * 3004491019003233992021094741759072321892899073652157 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH3) = N3.frac (39142603430265044380522608566259540829561243905760560904275679854861856975) (18767697838785688446225516253298346185727303001576404240588014437740729581397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18767697838785688446225516253298346185727303001576404240588014437740729581397 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (93838489193928442231127581266491730928636515007882021202940072188703647906985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18767697838785688446225516253298346185727303001576404240588014437740729581397 + (39142603430265044380522608566259540829561243905760560904275679854861856975 : Int) * 5) * (93838489193928442231127581266491730928636515007882021202940072188703647906985 : Int) = (18963410855937013668128129296129643889875109221105207045109392837015038866272 : Int) * 5 * 18767697838785688446225516253298346185727303001576404240588014437740729581397 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH3)) = N3.frac (18963410855937013668128129296129643889875109221105207045109392837015038866272) (93838489193928442231127581266491730928636515007882021202940072188703647906985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93838489193928442231127581266491730928636515007882021202940072188703647906985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (93838489193928442231127581266491730928636515007882021202940072188703647906985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18963410855937013668128129296129643889875109221105207045109392837015038866272 : Int) * 93838489193928442231127581266491730928636515007882021202940072188703647906985 = (18963410855937013668128129296129643889875109221105207045109392837015038866272 : Int) * 93838489193928442231127581266491730928636515007882021202940072188703647906985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH3)) = q11EdgeS005G003082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P08LogY ^ 2) 2 3 q11EdgeS005G003082P08LogH3 q11EdgeS005G003082P08LogH2 q11EdgeS005G003082P08LogH3_exact hBridge32
theorem q11EdgeS005G003082P08LogH1_exact : hsum (q11EdgeS005G003082P08LogY ^ 2) 1 5 = q11EdgeS005G003082P08LogH1 := by
  have hBridge1 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge8 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P08LogH1 = N3.frac (197098846435328704371215116124783270070972800063463024953051811746780607555840283008551311292406229163) (586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185) := by simp only [q11EdgeS005G003082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P08LogH2 = N3.frac (18963410855937013668128129296129643889875109221105207045109392837015038866272) (93838489193928442231127581266491730928636515007882021202940072188703647906985) := by simp only [q11EdgeS005G003082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93838489193928442231127581266491730928636515007882021202940072188703647906985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (90171850308774493064569 : Int) * (18963410855937013668128129296129643889875109221105207045109392837015038866272 : Int) * (586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 : Int) = (1709965845045341579747495366538538247379477702307645223282278536801617548876467488601655644652316768 : Int) * 6246548157435343347027321 * 93838489193928442231127581266491730928636515007882021202940072188703647906985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH2) = N3.frac (1709965845045341579747495366538538247379477702307645223282278536801617548876467488601655644652316768) (586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 + (1709965845045341579747495366538538247379477702307645223282278536801617548876467488601655644652316768 : Int) * 3) * (586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 : Int) = (197098846435328704371215116124783270070972800063463024953051811746780607555840283008551311292406229163 : Int) * 3 * 586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH2)) = N3.frac (197098846435328704371215116124783270070972800063463024953051811746780607555840283008551311292406229163) (586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (197098846435328704371215116124783270070972800063463024953051811746780607555840283008551311292406229163 : Int) * 586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 = (197098846435328704371215116124783270070972800063463024953051811746780607555840283008551311292406229163 : Int) * 586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH2)) = q11EdgeS005G003082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P08LogY ^ 2) 1 4 q11EdgeS005G003082P08LogH2 q11EdgeS005G003082P08LogH1 q11EdgeS005G003082P08LogH2_exact hBridge32
theorem q11EdgeS005G003082P08LogH0_exact : hsum (q11EdgeS005G003082P08LogY ^ 2) 0 6 = q11EdgeS005G003082P08LogH0 := by
  have hBridge1 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge8 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P08LogH0 = N3.frac (3679290923780565174625635375810733551535678545995066091138215915091644117838205864720280672068139745954142394762695629286457132) (3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385) := by simp only [q11EdgeS005G003082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P08LogH1 = N3.frac (197098846435328704371215116124783270070972800063463024953051811746780607555840283008551311292406229163) (586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185) := by simp only [q11EdgeS005G003082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (90171850308774493064569 : Int) * (197098846435328704371215116124783270070972800063463024953051811746780607555840283008551311292406229163 : Int) * (3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 : Int) = (17772767676798591022935507164988108699260316465510409688211651092481604960471325536369067183377157677528719328686517169825747 : Int) * 6246548157435343347027321 * 586166641770850088374402862274734195470779967083466139189308599629936970020891446559848966943261737185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH1) = N3.frac (17772767676798591022935507164988108699260316465510409688211651092481604960471325536369067183377157677528719328686517169825747) (3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 + (17772767676798591022935507164988108699260316465510409688211651092481604960471325536369067183377157677528719328686517169825747 : Int) * 1) * (3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 : Int) = (3679290923780565174625635375810733551535678545995066091138215915091644117838205864720280672068139745954142394762695629286457132 : Int) * 1 * 3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH1)) = N3.frac (3679290923780565174625635375810733551535678545995066091138215915091644117838205864720280672068139745954142394762695629286457132) (3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3679290923780565174625635375810733551535678545995066091138215915091644117838205864720280672068139745954142394762695629286457132 : Int) * 3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 = (3679290923780565174625635375810733551535678545995066091138215915091644117838205864720280672068139745954142394762695629286457132 : Int) * 3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P08LogY ^ 2) * q11EdgeS005G003082P08LogH1)) = q11EdgeS005G003082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P08LogY ^ 2) 0 5 q11EdgeS005G003082P08LogH1 q11EdgeS005G003082P08LogH0 q11EdgeS005G003082P08LogH1_exact hBridge32
theorem q11EdgeS005G003082P08LogP0_exact : (q11EdgeS005G003082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P08LogP0 := by
  have hBridge1 : q11EdgeS005G003082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082P08LogP1_exact : (q11EdgeS005G003082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P08LogP1 := by
  have hBridge1 : q11EdgeS005G003082P08LogP1 = N3.frac (90171850308774493064569) (6246548157435343347027321) := by simp only [q11EdgeS005G003082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge10 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (90171850308774493064569 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 1 * 6246548157435343347027321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P08LogP0 * (q11EdgeS005G003082P08LogY ^ 2)) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (90171850308774493064569 : Int) * 6246548157435343347027321 = (90171850308774493064569 : Int) * 6246548157435343347027321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P08LogP0 * (q11EdgeS005G003082P08LogY ^ 2)) = q11EdgeS005G003082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P08LogY ^ 2) 0 q11EdgeS005G003082P08LogP0 q11EdgeS005G003082P08LogP1 q11EdgeS005G003082P08LogP0_exact hBridge19
theorem q11EdgeS005G003082P08LogP2_exact : (q11EdgeS005G003082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P08LogP2 := by
  have hBridge1 : q11EdgeS005G003082P08LogP2 = N3.frac (8130962588108034640230399932581569481203155761) (39019363883158883013260970672195744440167520437041) := by simp only [q11EdgeS005G003082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P08LogP1 = N3.frac (90171850308774493064569) (6246548157435343347027321) := by simp only [q11EdgeS005G003082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge10 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge9.trans hBridge8
  have hInt11 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (39019363883158883013260970672195744440167520437041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (90171850308774493064569 : Int) * (90171850308774493064569 : Int) * (39019363883158883013260970672195744440167520437041 : Int) = (8130962588108034640230399932581569481203155761 : Int) * 6246548157435343347027321 * 6246548157435343347027321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P08LogP1 * (q11EdgeS005G003082P08LogY ^ 2)) = N3.frac (8130962588108034640230399932581569481203155761) (39019363883158883013260970672195744440167520437041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39019363883158883013260970672195744440167520437041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (39019363883158883013260970672195744440167520437041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8130962588108034640230399932581569481203155761 : Int) * 39019363883158883013260970672195744440167520437041 = (8130962588108034640230399932581569481203155761 : Int) * 39019363883158883013260970672195744440167520437041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P08LogP1 * (q11EdgeS005G003082P08LogY ^ 2)) = q11EdgeS005G003082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P08LogY ^ 2) 1 q11EdgeS005G003082P08LogP1 q11EdgeS005G003082P08LogP2 q11EdgeS005G003082P08LogP1_exact hBridge19
theorem q11EdgeS005G003082P08LogP3_exact : (q11EdgeS005G003082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P08LogP3 := by
  have hBridge1 : q11EdgeS005G003082P08LogP3 = N3.frac (733183941361123334643693936775882227078773771757164659934610737332009) (243736335568645304496435276016861638775679259760732522605039148542087397161) := by simp only [q11EdgeS005G003082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P08LogP2 = N3.frac (8130962588108034640230399932581569481203155761) (39019363883158883013260970672195744440167520437041) := by simp only [q11EdgeS005G003082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge10 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge9.trans hBridge8
  have hInt11 : (39019363883158883013260970672195744440167520437041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (243736335568645304496435276016861638775679259760732522605039148542087397161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8130962588108034640230399932581569481203155761 : Int) * (90171850308774493064569 : Int) * (243736335568645304496435276016861638775679259760732522605039148542087397161 : Int) = (733183941361123334643693936775882227078773771757164659934610737332009 : Int) * 39019363883158883013260970672195744440167520437041 * 6246548157435343347027321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P08LogP2 * (q11EdgeS005G003082P08LogY ^ 2)) = N3.frac (733183941361123334643693936775882227078773771757164659934610737332009) (243736335568645304496435276016861638775679259760732522605039148542087397161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (243736335568645304496435276016861638775679259760732522605039148542087397161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (243736335568645304496435276016861638775679259760732522605039148542087397161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (733183941361123334643693936775882227078773771757164659934610737332009 : Int) * 243736335568645304496435276016861638775679259760732522605039148542087397161 = (733183941361123334643693936775882227078773771757164659934610737332009 : Int) * 243736335568645304496435276016861638775679259760732522605039148542087397161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P08LogP2 * (q11EdgeS005G003082P08LogY ^ 2)) = q11EdgeS005G003082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P08LogY ^ 2) 2 q11EdgeS005G003082P08LogP2 q11EdgeS005G003082P08LogP3 q11EdgeS005G003082P08LogP2_exact hBridge19
theorem q11EdgeS005G003082P08LogP4_exact : (q11EdgeS005G003082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P08LogP4 := by
  have hBridge1 : q11EdgeS005G003082P08LogP4 = N3.frac (66112552609212508979854514587686639367568889828462470097190309872506524246015132345227489121) (1522510757846363865907539902012296611612415498918093868024178180856979142911406354700906407644835681) := by simp only [q11EdgeS005G003082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P08LogP3 = N3.frac (733183941361123334643693936775882227078773771757164659934610737332009) (243736335568645304496435276016861638775679259760732522605039148542087397161) := by simp only [q11EdgeS005G003082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge10 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge9.trans hBridge8
  have hInt11 : (243736335568645304496435276016861638775679259760732522605039148542087397161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1522510757846363865907539902012296611612415498918093868024178180856979142911406354700906407644835681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (733183941361123334643693936775882227078773771757164659934610737332009 : Int) * (90171850308774493064569 : Int) * (1522510757846363865907539902012296611612415498918093868024178180856979142911406354700906407644835681 : Int) = (66112552609212508979854514587686639367568889828462470097190309872506524246015132345227489121 : Int) * 243736335568645304496435276016861638775679259760732522605039148542087397161 * 6246548157435343347027321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P08LogP3 * (q11EdgeS005G003082P08LogY ^ 2)) = N3.frac (66112552609212508979854514587686639367568889828462470097190309872506524246015132345227489121) (1522510757846363865907539902012296611612415498918093868024178180856979142911406354700906407644835681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1522510757846363865907539902012296611612415498918093868024178180856979142911406354700906407644835681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1522510757846363865907539902012296611612415498918093868024178180856979142911406354700906407644835681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (66112552609212508979854514587686639367568889828462470097190309872506524246015132345227489121 : Int) * 1522510757846363865907539902012296611612415498918093868024178180856979142911406354700906407644835681 = (66112552609212508979854514587686639367568889828462470097190309872506524246015132345227489121 : Int) * 1522510757846363865907539902012296611612415498918093868024178180856979142911406354700906407644835681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P08LogP3 * (q11EdgeS005G003082P08LogY ^ 2)) = q11EdgeS005G003082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P08LogY ^ 2) 3 q11EdgeS005G003082P08LogP3 q11EdgeS005G003082P08LogP4 q11EdgeS005G003082P08LogP3_exact hBridge19
theorem q11EdgeS005G003082P08LogP5_exact : (q11EdgeS005G003082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P08LogP5 := by
  have hBridge1 : q11EdgeS005G003082P08LogP5 = N3.frac (5961491197408888894969335310160458939950789064285906800914241864398769315434617392977404889161913853398784398053849) (9510436769100692424942077580898040111263423972804040731038972114283538994487622179698471700999383346173022533594828862640601) := by simp only [q11EdgeS005G003082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P08LogP4 = N3.frac (66112552609212508979854514587686639367568889828462470097190309872506524246015132345227489121) (1522510757846363865907539902012296611612415498918093868024178180856979142911406354700906407644835681) := by simp only [q11EdgeS005G003082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge10 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge9.trans hBridge8
  have hInt11 : (1522510757846363865907539902012296611612415498918093868024178180856979142911406354700906407644835681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9510436769100692424942077580898040111263423972804040731038972114283538994487622179698471700999383346173022533594828862640601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (66112552609212508979854514587686639367568889828462470097190309872506524246015132345227489121 : Int) * (90171850308774493064569 : Int) * (9510436769100692424942077580898040111263423972804040731038972114283538994487622179698471700999383346173022533594828862640601 : Int) = (5961491197408888894969335310160458939950789064285906800914241864398769315434617392977404889161913853398784398053849 : Int) * 1522510757846363865907539902012296611612415498918093868024178180856979142911406354700906407644835681 * 6246548157435343347027321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P08LogP4 * (q11EdgeS005G003082P08LogY ^ 2)) = N3.frac (5961491197408888894969335310160458939950789064285906800914241864398769315434617392977404889161913853398784398053849) (9510436769100692424942077580898040111263423972804040731038972114283538994487622179698471700999383346173022533594828862640601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9510436769100692424942077580898040111263423972804040731038972114283538994487622179698471700999383346173022533594828862640601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9510436769100692424942077580898040111263423972804040731038972114283538994487622179698471700999383346173022533594828862640601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5961491197408888894969335310160458939950789064285906800914241864398769315434617392977404889161913853398784398053849 : Int) * 9510436769100692424942077580898040111263423972804040731038972114283538994487622179698471700999383346173022533594828862640601 = (5961491197408888894969335310160458939950789064285906800914241864398769315434617392977404889161913853398784398053849 : Int) * 9510436769100692424942077580898040111263423972804040731038972114283538994487622179698471700999383346173022533594828862640601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P08LogP4 * (q11EdgeS005G003082P08LogY ^ 2)) = q11EdgeS005G003082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P08LogY ^ 2) 4 q11EdgeS005G003082P08LogP4 q11EdgeS005G003082P08LogP5 q11EdgeS005G003082P08LogP4_exact hBridge19
theorem q11EdgeS005G003082P08LogP6_exact : (q11EdgeS005G003082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P08LogP6 := by
  have hBridge1 : q11EdgeS005G003082P08LogP6 = N3.frac (537558691869831140492660765550473687465470028358802156734526658849709851283309432506594803148652487255446378204833558876143521471495976081) (59407401276431270189197791807970101214868274508194085495504800028988045985938867615907407778244117545842983646548276239940438217516863816787750859921) := by simp only [q11EdgeS005G003082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P08LogP5 = N3.frac (5961491197408888894969335310160458939950789064285906800914241864398769315434617392977404889161913853398784398053849) (9510436769100692424942077580898040111263423972804040731038972114283538994487622179698471700999383346173022533594828862640601) := by simp only [q11EdgeS005G003082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge10 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge9.trans hBridge8
  have hInt11 : (9510436769100692424942077580898040111263423972804040731038972114283538994487622179698471700999383346173022533594828862640601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (59407401276431270189197791807970101214868274508194085495504800028988045985938867615907407778244117545842983646548276239940438217516863816787750859921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5961491197408888894969335310160458939950789064285906800914241864398769315434617392977404889161913853398784398053849 : Int) * (90171850308774493064569 : Int) * (59407401276431270189197791807970101214868274508194085495504800028988045985938867615907407778244117545842983646548276239940438217516863816787750859921 : Int) = (537558691869831140492660765550473687465470028358802156734526658849709851283309432506594803148652487255446378204833558876143521471495976081 : Int) * 9510436769100692424942077580898040111263423972804040731038972114283538994487622179698471700999383346173022533594828862640601 * 6246548157435343347027321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P08LogP5 * (q11EdgeS005G003082P08LogY ^ 2)) = N3.frac (537558691869831140492660765550473687465470028358802156734526658849709851283309432506594803148652487255446378204833558876143521471495976081) (59407401276431270189197791807970101214868274508194085495504800028988045985938867615907407778244117545842983646548276239940438217516863816787750859921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59407401276431270189197791807970101214868274508194085495504800028988045985938867615907407778244117545842983646548276239940438217516863816787750859921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (59407401276431270189197791807970101214868274508194085495504800028988045985938867615907407778244117545842983646548276239940438217516863816787750859921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (537558691869831140492660765550473687465470028358802156734526658849709851283309432506594803148652487255446378204833558876143521471495976081 : Int) * 59407401276431270189197791807970101214868274508194085495504800028988045985938867615907407778244117545842983646548276239940438217516863816787750859921 = (537558691869831140492660765550473687465470028358802156734526658849709851283309432506594803148652487255446378204833558876143521471495976081 : Int) * 59407401276431270189197791807970101214868274508194085495504800028988045985938867615907407778244117545842983646548276239940438217516863816787750859921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P08LogP5 * (q11EdgeS005G003082P08LogY ^ 2)) = q11EdgeS005G003082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P08LogY ^ 2) 5 q11EdgeS005G003082P08LogP5 q11EdgeS005G003082P08LogP6 q11EdgeS005G003082P08LogP5_exact hBridge19
def q11EdgeS005G003082P08LogPositive : QI := ⟨((265490022195 : Rat) / 1099511627776), ((132745011101 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082P08LogPositive_exact : logPos q11EdgeS005G003082P08LogArgument q11EdgeS005G003082P08LogK = q11EdgeS005G003082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082P08LogArgument q11EdgeS005G003082P08LogK q11EdgeS005G003082P08LogDown q11EdgeS005G003082P08LogUp q11EdgeS005G003082P08LogY q11EdgeS005G003082P08LogH0 q11EdgeS005G003082P08LogP6 q11EdgeS005G003082P08LogPositive
    q11EdgeS005G003082P08LogDown_exact q11EdgeS005G003082P08LogUp_exact q11EdgeS005G003082P08LogY_exact q11EdgeS005G003082P08LogH0_exact q11EdgeS005G003082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P08LogDown = N3.frac (1399797908363) (1099511627776) := by simp only [q11EdgeS005G003082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P08LogUp = N3.frac (349949477091) (274877906944) := by simp only [q11EdgeS005G003082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P08LogY = N3.frac (300286280587) (2499309536139) := by simp only [q11EdgeS005G003082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082P08LogH0 = N3.frac (3679290923780565174625635375810733551535678545995066091138215915091644117838205864720280672068139745954142394762695629286457132) (3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385) := by simp only [q11EdgeS005G003082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P08LogP6 = N3.frac (537558691869831140492660765550473687465470028358802156734526658849709851283309432506594803148652487255446378204833558876143521471495976081) (59407401276431270189197791807970101214868274508194085495504800028988045985938867615907407778244117545842983646548276239940438217516863816787750859921) := by simp only [q11EdgeS005G003082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1399797908363 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2499309536139 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2499309536139 ≤ (300286280587 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G003082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (300286280587 : Int) * (3679290923780565174625635375810733551535678545995066091138215915091644117838205864720280672068139745954142394762695629286457132 : Int) * (9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515 : Int) = (1104840586699573224845074197143855127862737792604110601361139618477798413388311578162063166162046345336712501188662939016391600938899296484 : Int) * 2499309536139 * 3661518156103766583602699868645745442836418229529555681450004263999162512877734539183911604884762588276613675434009112116631385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogH0) = N3.frac (1104840586699573224845074197143855127862737792604110601361139618477798413388311578162063166162046345336712501188662939016391600938899296484) (9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1104840586699573224845074197143855127862737792604110601361139618477798413388311578162063166162046345336712501188662939016391600938899296484 : Int) * (9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515 : Int) = (2209681173399146449690148394287710255725475585208221202722279236955596826776623156324126332324092690673425002377325878032783201877798592968 : Int) * 1 * 9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogH0)) = N3.frac (2209681173399146449690148394287710255725475585208221202722279236955596826776623156324126332324092690673425002377325878032783201877798592968) (9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (59407401276431270189197791807970101214868274508194085495504800028988045985938867615907407778244117545842983646548276239940438217516863816787750859921 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (148477484527420874409878511812100847830513307531061878174353409730098066966692872137524472151817225999406218525382335017715571706410460890345826682726252876185019 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (300286280587 : Int) * (537558691869831140492660765550473687465470028358802156734526658849709851283309432506594803148652487255446378204833558876143521471495976081 : Int) * (148477484527420874409878511812100847830513307531061878174353409730098066966692872137524472151817225999406218525382335017715571706410460890345826682726252876185019 : Int) = (161421500178804789534289348058295765225016677809590111548404823949975599065997898279619065786212291858944412669549571420315417869071899796100606639547 : Int) * 2499309536139 * 59407401276431270189197791807970101214868274508194085495504800028988045985938867615907407778244117545842983646548276239940438217516863816787750859921 := by decide +kernel
  have hBridge31 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogP6) = N3.frac (161421500178804789534289348058295765225016677809590111548404823949975599065997898279619065786212291858944412669549571420315417869071899796100606639547) (148477484527420874409878511812100847830513307531061878174353409730098066966692872137524472151817225999406218525382335017715571706410460890345826682726252876185019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2499309536139 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (300286280587 : Int) * (300286280587 : Int) * (6246548157435343347027321 : Int) = (90171850308774493064569 : Int) * 2499309536139 * 2499309536139 := by decide +kernel
  have hBridge36 : (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) = N3.frac (90171850308774493064569) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G003082P08LogY ^ 2) = (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogY) := pow_two q11EdgeS005G003082P08LogY
  have hBridge38 : (q11EdgeS005G003082P08LogY ^ 2) = N3.frac (90171850308774493064569) (6246548157435343347027321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6246548157435343347027321 - (90171850308774493064569 : Int) * 1) * (6246548157435343347027321 : Int) = (6156376307126568853962752 : Int) * 1 * 6246548157435343347027321 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G003082P08LogY ^ 2)) = N3.frac (6156376307126568853962752) (6246548157435343347027321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (148477484527420874409878511812100847830513307531061878174353409730098066966692872137524472151817225999406218525382335017715571706410460890345826682726252876185019 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6246548157435343347027321 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (146334142449269521053316809171635715371114288942320057660310444800509343177819700843939339487152218413446767831411087554235225663532016591101566809655155074531328 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6156376307126568853962752 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (161421500178804789534289348058295765225016677809590111548404823949975599065997898279619065786212291858944412669549571420315417869071899796100606639547 : Int) * 6246548157435343347027321 * (146334142449269521053316809171635715371114288942320057660310444800509343177819700843939339487152218413446767831411087554235225663532016591101566809655155074531328 : Int) = (161421500178804789534289348058295765225016677809590111548404823949975599065997898279619065786212291858944412669549571420315417869071899796100606639547 : Int) * 148477484527420874409878511812100847830513307531061878174353409730098066966692872137524472151817225999406218525382335017715571706410460890345826682726252876185019 * (6156376307126568853962752 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogP6) / ((1 : Rat) - (q11EdgeS005G003082P08LogY ^ 2))) = N3.frac (161421500178804789534289348058295765225016677809590111548404823949975599065997898279619065786212291858944412669549571420315417869071899796100606639547) (146334142449269521053316809171635715371114288942320057660310444800509343177819700843939339487152218413446767831411087554235225663532016591101566809655155074531328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (146334142449269521053316809171635715371114288942320057660310444800509343177819700843939339487152218413446767831411087554235225663532016591101566809655155074531328 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (73167071224634760526658404585817857685557144471160028830155222400254671588909850421969669743576109206723383915705543777117612831766008295550783404827577537265664 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (161421500178804789534289348058295765225016677809590111548404823949975599065997898279619065786212291858944412669549571420315417869071899796100606639547 : Int) * (73167071224634760526658404585817857685557144471160028830155222400254671588909850421969669743576109206723383915705543777117612831766008295550783404827577537265664 : Int) = (161421500178804789534289348058295765225016677809590111548404823949975599065997898279619065786212291858944412669549571420315417869071899796100606639547 : Int) * 1 * 146334142449269521053316809171635715371114288942320057660310444800509343177819700843939339487152218413446767831411087554235225663532016591101566809655155074531328 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogP6) / ((1 : Rat) - (q11EdgeS005G003082P08LogY ^ 2)))) = N3.frac (161421500178804789534289348058295765225016677809590111548404823949975599065997898279619065786212291858944412669549571420315417869071899796100606639547) (73167071224634760526658404585817857685557144471160028830155222400254671588909850421969669743576109206723383915705543777117612831766008295550783404827577537265664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G003082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G003082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G003082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G003082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((349949477091 : Int) * 1099511627776 - (1399797908363 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G003082P08LogUp - q11EdgeS005G003082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1399797908363 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1399797908363 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1399797908363 : Int) = (1 : Int) * 1099511627776 * (1399797908363 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G003082P08LogUp - q11EdgeS005G003082P08LogDown) / q11EdgeS005G003082P08LogDown) = N3.frac (1) (1399797908363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (73167071224634760526658404585817857685557144471160028830155222400254671588909850421969669743576109206723383915705543777117612831766008295550783404827577537265664 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (9389774140494794267587828588513291736313166873798870366536586874699349520576764137486107617092267348196167602515544784730093646743304397929017203619539117282426880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2209681173399146449690148394287710255725475585208221202722279236955596826776623156324126332324092690673425002377325878032783201877798592968 : Int) * 73167071224634760526658404585817857685557144471160028830155222400254671588909850421969669743576109206723383915705543777117612831766008295550783404827577537265664 - (161421500178804789534289348058295765225016677809590111548404823949975599065997898279619065786212291858944412669549571420315417869071899796100606639547 : Int) * 9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515) * (9389774140494794267587828588513291736313166873798870366536586874699349520576764137486107617092267348196167602515544784730093646743304397929017203619539117282426880 : Int) = (2267271470348974352583019404055705015336869705970063597326770133991404690150161608668936969900262944764182100877950766341181130132172800882350858930705084928112791 : Int) * 9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515 * 73167071224634760526658404585817857685557144471160028830155222400254671588909850421969669743576109206723383915705543777117612831766008295550783404827577537265664 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogP6) / ((1 : Rat) - (q11EdgeS005G003082P08LogY ^ 2))))) = N3.frac (2267271470348974352583019404055705015336869705970063597326770133991404690150161608668936969900262944764182100877950766341181130132172800882350858930705084928112791) (9389774140494794267587828588513291736313166873798870366536586874699349520576764137486107617092267348196167602515544784730093646743304397929017203619539117282426880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G003082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9389774140494794267587828588513291736313166873798870366536586874699349520576764137486107617092267348196167602515544784730093646743304397929017203619539117282426880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (9389774140494794267587828588513291736313166873798870366536586874699349520576764137486107617092267348196167602515544784730093646743304397929017203619539117282426880 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2267271470348974352583019404055705015336869705970063597326770133991404690150161608668936969900262944764182100877950766341181130132172800882350858930705084928112791 : Int) * 1 + (0 : Int) * 9389774140494794267587828588513291736313166873798870366536586874699349520576764137486107617092267348196167602515544784730093646743304397929017203619539117282426880) * (9389774140494794267587828588513291736313166873798870366536586874699349520576764137486107617092267348196167602515544784730093646743304397929017203619539117282426880 : Int) = (2267271470348974352583019404055705015336869705970063597326770133991404690150161608668936969900262944764182100877950766341181130132172800882350858930705084928112791 : Int) * 9389774140494794267587828588513291736313166873798870366536586874699349520576764137486107617092267348196167602515544784730093646743304397929017203619539117282426880 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogP6) / ((1 : Rat) - (q11EdgeS005G003082P08LogY ^ 2))))) + ((q11EdgeS005G003082P08LogK : Rat) * L2.lo)) = N3.frac (2267271470348974352583019404055705015336869705970063597326770133991404690150161608668936969900262944764182100877950766341181130132172800882350858930705084928112791) (9389774140494794267587828588513291736313166873798870366536586874699349520576764137486107617092267348196167602515544784730093646743304397929017203619539117282426880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (73167071224634760526658404585817857685557144471160028830155222400254671588909850421969669743576109206723383915705543777117612831766008295550783404827577537265664 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2209681173399146449690148394287710255725475585208221202722279236955596826776623156324126332324092690673425002377325878032783201877798592968 : Int) * 73167071224634760526658404585817857685557144471160028830155222400254671588909850421969669743576109206723383915705543777117612831766008295550783404827577537265664 + (161421500178804789534289348058295765225016677809590111548404823949975599065997898279619065786212291858944412669549571420315417869071899796100606639547 : Int) * 9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515) * (28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 : Int) = (6801814411171217612886737900108517844015496857133453633893694787866485784891966037287629291376095514947929767365239496779096560390161274406237939635112721896789563 : Int) * 9151267244296231451614792572173034272851361585701717442395582203975318957144928325148921032816115031054764364570677213509317231311599122515 * 73167071224634760526658404585817857685557144471160028830155222400254671588909850421969669743576109206723383915705543777117612831766008295550783404827577537265664 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogP6) / ((1 : Rat) - (q11EdgeS005G003082P08LogY ^ 2))))) = N3.frac (6801814411171217612886737900108517844015496857133453633893694787866485784891966037287629291376095514947929767365239496779096560390161274406237939635112721896789563) (28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1399797908363 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((6801814411171217612886737900108517844015496857133453633893694787866485784891966037287629291376095514947929767365239496779096560390161274406237939635112721896789563 : Int) * 1399797908363 + (1 : Int) * 28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640) * (28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 : Int) = (6801814411191341462374716578698332699944997990883205308097680491611060141095974278497027713232750194072733226867398466292475007603009876978921503368444803698742843 : Int) * 28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 * 1399797908363 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogP6) / ((1 : Rat) - (q11EdgeS005G003082P08LogY ^ 2))))) + ((q11EdgeS005G003082P08LogUp - q11EdgeS005G003082P08LogDown) / q11EdgeS005G003082P08LogDown)) = N3.frac (6801814411191341462374716578698332699944997990883205308097680491611060141095974278497027713232750194072733226867398466292475007603009876978921503368444803698742843) (28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G003082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((6801814411191341462374716578698332699944997990883205308097680491611060141095974278497027713232750194072733226867398466292475007603009876978921503368444803698742843 : Int) * 1 + (0 : Int) * 28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640) * (28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 : Int) = (6801814411191341462374716578698332699944997990883205308097680491611060141095974278497027713232750194072733226867398466292475007603009876978921503368444803698742843 : Int) * 28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogP6) / ((1 : Rat) - (q11EdgeS005G003082P08LogY ^ 2))))) + ((q11EdgeS005G003082P08LogUp - q11EdgeS005G003082P08LogDown) / q11EdgeS005G003082P08LogDown)) + ((q11EdgeS005G003082P08LogK : Rat) * L2.hi)) = N3.frac (6801814411191341462374716578698332699944997990883205308097680491611060141095974278497027713232750194072733226867398466292475007603009876978921503368444803698742843) (28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9389774140494794267587828588513291736313166873798870366536586874699349520576764137486107617092267348196167602515544784730093646743304397929017203619539117282426880 : Nat) := by decide +kernel
  have hInt113 : (265490022195 : Int) * 9389774140494794267587828588513291736313166873798870366536586874699349520576764137486107617092267348196167602515544784730093646743304397929017203619539117282426880 ≤ (2267271470348974352583019404055705015336869705970063597326770133991404690150161608668936969900262944764182100877950766341181130132172800882350858930705084928112791 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2267271470348974352583019404055705015336869705970063597326770133991404690150161608668936969900262944764182100877950766341181130132172800882350858930705084928112791 : Int) * 1099511627776 < ((265490022195 : Int)+1) * 9389774140494794267587828588513291736313166873798870366536586874699349520576764137486107617092267348196167602515544784730093646743304397929017203619539117282426880 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogP6) / ((1 : Rat) - (q11EdgeS005G003082P08LogY ^ 2))))) + ((q11EdgeS005G003082P08LogK : Rat) * L2.lo))) = N3.frac (265490022195) 1099511627776 := root129_rdn_cert (265490022195 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 : Nat) := by decide +kernel
  have hInt117 : ((265490022202 : Int)-1) * 28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 < (6801814411191341462374716578698332699944997990883205308097680491611060141095974278497027713232750194072733226867398466292475007603009876978921503368444803698742843 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (6801814411191341462374716578698332699944997990883205308097680491611060141095974278497027713232750194072733226867398466292475007603009876978921503368444803698742843 : Int) * 1099511627776 ≤ (265490022202 : Int) * 28169322421484382802763485765539875208939500621396611099609760624098048561730292412458322851276802044588502807546634354190280940229913193787051610858617351847280640 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogP6) / ((1 : Rat) - (q11EdgeS005G003082P08LogY ^ 2))))) + ((q11EdgeS005G003082P08LogUp - q11EdgeS005G003082P08LogDown) / q11EdgeS005G003082P08LogDown)) + ((q11EdgeS005G003082P08LogK : Rat) * L2.hi))) = N3.frac (265490022202) 1099511627776 := root129_rup_cert (265490022202 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G003082P08LogPositive.lo = N3.frac (265490022195) (1099511627776) := by simp only [q11EdgeS005G003082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G003082P08LogPositive.hi = N3.frac (132745011101) (549755813888) := by simp only [q11EdgeS005G003082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (265490022195 : Int) * 1099511627776 = (265490022195 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogP6) / ((1 : Rat) - (q11EdgeS005G003082P08LogY ^ 2))))) + ((q11EdgeS005G003082P08LogK : Rat) * L2.lo))) = q11EdgeS005G003082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (265490022202 : Int) * 549755813888 = (132745011101 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P08LogY * q11EdgeS005G003082P08LogP6) / ((1 : Rat) - (q11EdgeS005G003082P08LogY ^ 2))))) + ((q11EdgeS005G003082P08LogUp - q11EdgeS005G003082P08LogDown) / q11EdgeS005G003082P08LogDown)) + ((q11EdgeS005G003082P08LogK : Rat) * L2.hi))) = q11EdgeS005G003082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G003082P08LogValue : QI := ⟨((265490022195 : Rat) / 1099511627776), ((132745011101 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082P08LogValue_exact : logI q11EdgeS005G003082P08LogArgument = q11EdgeS005G003082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082P08LogArgument q11EdgeS005G003082P08LogK q11EdgeS005G003082P08LogPositive q11EdgeS005G003082P08LogValue q11EdgeS005G003082P08LogK_exact q11EdgeS005G003082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P08LogArgument = N3.frac (85661557627192463863826298615577168618397201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 67285340335009982600929153190114580025000000 < (85661557627192463863826298615577168618397201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P08LogPositive.lo = N3.frac (265490022195) (1099511627776) := by simp only [q11EdgeS005G003082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082P08LogPositive.hi = N3.frac (132745011101) (549755813888) := by simp only [q11EdgeS005G003082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082P08LogValue.lo = N3.frac (265490022195) (1099511627776) := by simp only [q11EdgeS005G003082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082P08LogValue.hi = N3.frac (132745011101) (549755813888) := by simp only [q11EdgeS005G003082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (265490022195 : Int) * 1099511627776 = (265490022195 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P08LogPositive.lo = q11EdgeS005G003082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (132745011101 : Int) * 549755813888 = (132745011101 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082P08LogPositive.hi = q11EdgeS005G003082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082P08AtanMagnitude : Rat := ((1297489583017183781399 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082P08AtanReduced : Rat := ((1297489583017183781399 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082P08AtanRatio : Rat := ((-3973997058981264874404 : Rat) / 37953311147217183781399)
def q11EdgeS005G003082P08AtanDown : Rat := ((-115127134973 : Rat) / 1099511627776)
def q11EdgeS005G003082P08AtanUp : Rat := ((-28781783743 : Rat) / 274877906944)
def q11EdgeS005G003082P08AtanIndex : Nat := 1
theorem q11EdgeS005G003082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082P08AtanArgument = q11EdgeS005G003082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082P08AtanArgument = N3.frac (1297489583017183781399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9163955391050000000000 ≤ (1297489583017183781399 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P08AtanMagnitude = N3.frac (1297489583017183781399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1297489583017183781399 : Int) * 9163955391050000000000 = (1297489583017183781399 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P08AtanArgument = q11EdgeS005G003082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082P08AtanMagnitude = q11EdgeS005G003082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G003082P08AtanMagnitude = N3.frac (1297489583017183781399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1297489583017183781399 : Int) * 1 ≤ (1 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G003082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P08AtanReduced = N3.frac (1297489583017183781399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1297489583017183781399 : Int) * 9163955391050000000000 = (1297489583017183781399 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P08AtanMagnitude = q11EdgeS005G003082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P08AtanIndex_exact : atIdx q11EdgeS005G003082P08AtanReduced = q11EdgeS005G003082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G003082P08AtanReduced = N3.frac (1297489583017183781399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9163955391050000000000 ≤ (1297489583017183781399 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1297489583017183781399 : Int) * 8 < (3 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G003082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G003082P08AtanIndex]
theorem q11EdgeS005G003082P08AtanRatio_exact : (q11EdgeS005G003082P08AtanReduced - (q11EdgeS005G003082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082P08AtanReduced * ((q11EdgeS005G003082P08AtanIndex : Rat) / 4)) = q11EdgeS005G003082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G003082P08AtanReduced = N3.frac (1297489583017183781399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G003082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G003082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1297489583017183781399 : Int) * 4 - (1 : Int) * 9163955391050000000000) * (9163955391050000000000 : Int) = (-993499264745316218601 : Int) * 9163955391050000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082P08AtanReduced - ((q11EdgeS005G003082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-993499264745316218601) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36655821564200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1297489583017183781399 : Int) * (1 : Int) * (36655821564200000000000 : Int) = (1297489583017183781399 : Int) * 9163955391050000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P08AtanReduced * ((q11EdgeS005G003082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1297489583017183781399) (36655821564200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (36655821564200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36655821564200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 36655821564200000000000 + (1297489583017183781399 : Int) * 1) * (36655821564200000000000 : Int) = (37953311147217183781399 : Int) * 1 * 36655821564200000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082P08AtanReduced * ((q11EdgeS005G003082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37953311147217183781399) (36655821564200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (36655821564200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37953311147217183781399 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37953311147217183781399 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-993499264745316218601 : Int) * 36655821564200000000000 * (37953311147217183781399 : Int) = (-3973997058981264874404 : Int) * 9163955391050000000000 * (37953311147217183781399 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082P08AtanReduced - ((q11EdgeS005G003082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P08AtanReduced * ((q11EdgeS005G003082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3973997058981264874404) (37953311147217183781399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082P08AtanRatio = N3.frac (-3973997058981264874404) (37953311147217183781399) := by simp only [q11EdgeS005G003082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (37953311147217183781399 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (37953311147217183781399 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-3973997058981264874404 : Int) * 37953311147217183781399 = (-3973997058981264874404 : Int) * 37953311147217183781399 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082P08AtanReduced - ((q11EdgeS005G003082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P08AtanReduced * ((q11EdgeS005G003082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082P08AtanDown_exact : rdn q11EdgeS005G003082P08AtanRatio = q11EdgeS005G003082P08AtanDown := by
  have hBridge1 : q11EdgeS005G003082P08AtanRatio = N3.frac (-3973997058981264874404) (37953311147217183781399) := by simp only [q11EdgeS005G003082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (37953311147217183781399 : Nat) := by decide +kernel
  have hInt3 : (-115127134973 : Int) * 37953311147217183781399 ≤ (-3973997058981264874404 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3973997058981264874404 : Int) * 1099511627776 < ((-115127134973 : Int)+1) * 37953311147217183781399 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082P08AtanRatio) = N3.frac (-115127134973) 1099511627776 := root129_rdn_cert (-115127134973 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-115127134973 : Int) * 1099511627776 = (-115127134973 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082P08AtanRatio) = q11EdgeS005G003082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082P08AtanUp_exact : rup q11EdgeS005G003082P08AtanRatio = q11EdgeS005G003082P08AtanUp := by
  have hBridge1 : q11EdgeS005G003082P08AtanRatio = N3.frac (-3973997058981264874404) (37953311147217183781399) := by simp only [q11EdgeS005G003082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (37953311147217183781399 : Nat) := by decide +kernel
  have hInt3 : ((-115127134972 : Int)-1) * 37953311147217183781399 < (-3973997058981264874404 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3973997058981264874404 : Int) * 1099511627776 ≤ (-115127134972 : Int) * 37953311147217183781399 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082P08AtanRatio) = N3.frac (-115127134972) 1099511627776 := root129_rup_cert (-115127134972 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P08AtanUp = N3.frac (-28781783743) (274877906944) := by simp only [q11EdgeS005G003082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-115127134972 : Int) * 274877906944 = (-28781783743 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082P08AtanRatio) = q11EdgeS005G003082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082P08AtanH0 : Rat := ((8915010144173837369911505476531391332575157309656789072109764555748939450740623778104163471493162963040912707324804804131853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G003082P08AtanH1 : Rat := ((2450962199520335145756505844573457095689152157994390008400602866649370024548722089745155097443922203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G003082P08AtanH2 : Rat := ((1214917344421276471204234521239243966395684884355615064565996057739558748413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G003082P08AtanH3 : Rat := ((143465926782483543955253030486913074823884865877999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G003082P08AtanH4 : Rat := ((13178895700897098684371375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G003082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P08AtanP1 : Rat := ((13254257207091359710729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G003082P08AtanP2 : Rat := ((175675334111733251057726913544550486557711441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G003082P08AtanP3 : Rat := ((2328446063258623033800085692867168866134611612806854007214013750489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G003082P08AtanP4 : Rat := ((30861823015269108409428377027385093656166450287422391265433970077663534799662703422296481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G003082P08AtanP5 : Rat := ((409050540124108578403374953259907231778080004781389390768385716457541759602470070207565507336419691833034644649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G003082P08AtanP6 : Rat := ((5421661069504579538772736794850333323353185348244945337625062321736540638808356812818140435186395579792291909852097604244367947739121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G003082P08AtanH6_exact : hsum (-q11EdgeS005G003082P08AtanDown ^ 2) 6 0 = q11EdgeS005G003082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge8 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (-13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082P08AtanH5_exact : hsum (-q11EdgeS005G003082P08AtanDown ^ 2) 5 1 = q11EdgeS005G003082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge8 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (-13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-13254257207091359710729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH6)) = q11EdgeS005G003082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P08AtanDown ^ 2) 5 0 q11EdgeS005G003082P08AtanH6 q11EdgeS005G003082P08AtanH5 q11EdgeS005G003082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cdbd94677801c3c4 : q11EdgeS005G003082P08AtanH4 = N3.frac (13178895700897098684371375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanH4_exact : hsum (-q11EdgeS005G003082P08AtanDown ^ 2) 4 2 = q11EdgeS005G003082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge8 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (-13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P08AtanH4 = N3.frac (13178895700897098684371375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdbd94677801c3c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13254257207091359710729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13254257207091359710729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH5) = N3.frac (-13254257207091359710729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13254257207091359710729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13178895700897098684371375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH5)) = N3.frac (13178895700897098684371375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13178895700897098684371375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13178895700897098684371375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH5)) = q11EdgeS005G003082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P08AtanDown ^ 2) 4 1 q11EdgeS005G003082P08AtanH5 q11EdgeS005G003082P08AtanH4 q11EdgeS005G003082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_75b8c54f35a9beb3 : q11EdgeS005G003082P08AtanH3 = N3.frac (143465926782483543955253030486913074823884865877999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanH3_exact : hsum (-q11EdgeS005G003082P08AtanDown ^ 2) 3 3 = q11EdgeS005G003082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge8 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (-13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P08AtanH3 = N3.frac (143465926782483543955253030486913074823884865877999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75b8c54f35a9beb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P08AtanH4 = N3.frac (13178895700897098684371375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdbd94677801c3c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13254257207091359710729 : Int) * (13178895700897098684371375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-174676473325120706701681135999849160293207982375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH4) = N3.frac (-174676473325120706701681135999849160293207982375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-174676473325120706701681135999849160293207982375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143465926782483543955253030486913074823884865877999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH4)) = N3.frac (143465926782483543955253030486913074823884865877999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143465926782483543955253030486913074823884865877999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143465926782483543955253030486913074823884865877999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH4)) = q11EdgeS005G003082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P08AtanDown ^ 2) 3 2 q11EdgeS005G003082P08AtanH4 q11EdgeS005G003082P08AtanH3 q11EdgeS005G003082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8adba240c151ec3e : q11EdgeS005G003082P08AtanH2 = N3.frac (1214917344421276471204234521239243966395684884355615064565996057739558748413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanH2_exact : hsum (-q11EdgeS005G003082P08AtanDown ^ 2) 2 4 = q11EdgeS005G003082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge8 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (-13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P08AtanH2 = N3.frac (1214917344421276471204234521239243966395684884355615064565996057739558748413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8adba240c151ec3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P08AtanH3 = N3.frac (143465926782483543955253030486913074823884865877999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75b8c54f35a9beb3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13254257207091359710729 : Int) * (143465926782483543955253030486913074823884865877999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1901534294028773839398129355119713014552291235837774682455407951245351271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH3) = N3.frac (-1901534294028773839398129355119713014552291235837774682455407951245351271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1901534294028773839398129355119713014552291235837774682455407951245351271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214917344421276471204234521239243966395684884355615064565996057739558748413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH3)) = N3.frac (1214917344421276471204234521239243966395684884355615064565996057739558748413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214917344421276471204234521239243966395684884355615064565996057739558748413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214917344421276471204234521239243966395684884355615064565996057739558748413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH3)) = q11EdgeS005G003082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P08AtanDown ^ 2) 2 3 q11EdgeS005G003082P08AtanH3 q11EdgeS005G003082P08AtanH2 q11EdgeS005G003082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bc298edb4d16a3dd : q11EdgeS005G003082P08AtanH1 = N3.frac (2450962199520335145756505844573457095689152157994390008400602866649370024548722089745155097443922203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanH1_exact : hsum (-q11EdgeS005G003082P08AtanDown ^ 2) 1 5 = q11EdgeS005G003082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge8 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (-13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P08AtanH1 = N3.frac (2450962199520335145756505844573457095689152157994390008400602866649370024548722089745155097443922203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc298edb4d16a3dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P08AtanH2 = N3.frac (1214917344421276471204234521239243966395684884355615064565996057739558748413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8adba240c151ec3e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13254257207091359710729 : Int) * (1214917344421276471204234521239243966395684884355615064565996057739558748413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-16102826968315999409744226052375596676971565327543940888230190385293758727917745531366112967823077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH2) = N3.frac (-16102826968315999409744226052375596676971565327543940888230190385293758727917745531366112967823077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-16102826968315999409744226052375596676971565327543940888230190385293758727917745531366112967823077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2450962199520335145756505844573457095689152157994390008400602866649370024548722089745155097443922203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH2)) = N3.frac (2450962199520335145756505844573457095689152157994390008400602866649370024548722089745155097443922203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2450962199520335145756505844573457095689152157994390008400602866649370024548722089745155097443922203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2450962199520335145756505844573457095689152157994390008400602866649370024548722089745155097443922203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH2)) = q11EdgeS005G003082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P08AtanDown ^ 2) 1 4 q11EdgeS005G003082P08AtanH2 q11EdgeS005G003082P08AtanH1 q11EdgeS005G003082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ca08454fdd08f721 : q11EdgeS005G003082P08AtanH0 = N3.frac (8915010144173837369911505476531391332575157309656789072109764555748939450740623778104163471493162963040912707324804804131853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanH0_exact : hsum (-q11EdgeS005G003082P08AtanDown ^ 2) 0 6 = q11EdgeS005G003082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge8 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (-13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P08AtanH0 = N3.frac (8915010144173837369911505476531391332575157309656789072109764555748939450740623778104163471493162963040912707324804804131853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca08454fdd08f721
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P08AtanH1 = N3.frac (2450962199520335145756505844573457095689152157994390008400602866649370024548722089745155097443922203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc298edb4d16a3dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13254257207091359710729 : Int) * (2450962199520335145756505844573457095689152157994390008400602866649370024548722089745155097443922203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-32485683397300893246254454459044811977273262496470399848470114664404559547730961287557677622514622884491783560765260415987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH1) = N3.frac (-32485683397300893246254454459044811977273262496470399848470114664404559547730961287557677622514622884491783560765260415987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-32485683397300893246254454459044811977273262496470399848470114664404559547730961287557677622514622884491783560765260415987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915010144173837369911505476531391332575157309656789072109764555748939450740623778104163471493162963040912707324804804131853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH1)) = N3.frac (8915010144173837369911505476531391332575157309656789072109764555748939450740623778104163471493162963040912707324804804131853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915010144173837369911505476531391332575157309656789072109764555748939450740623778104163471493162963040912707324804804131853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915010144173837369911505476531391332575157309656789072109764555748939450740623778104163471493162963040912707324804804131853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P08AtanDown ^ 2)) * q11EdgeS005G003082P08AtanH1)) = q11EdgeS005G003082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P08AtanDown ^ 2) 0 5 q11EdgeS005G003082P08AtanH1 q11EdgeS005G003082P08AtanH0 q11EdgeS005G003082P08AtanH1_exact hBridge33
theorem q11EdgeS005G003082P08AtanP0_exact : (q11EdgeS005G003082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G003082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_07d0b62a70b69746 : q11EdgeS005G003082P08AtanP1 = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanP1_exact : (q11EdgeS005G003082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G003082P08AtanP1 = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07d0b62a70b69746
  have hBridge2 : q11EdgeS005G003082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge10 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13254257207091359710729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P08AtanP0 * (q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13254257207091359710729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13254257207091359710729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P08AtanP0 * (q11EdgeS005G003082P08AtanDown ^ 2)) = q11EdgeS005G003082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P08AtanDown ^ 2) 0 q11EdgeS005G003082P08AtanP0 q11EdgeS005G003082P08AtanP1 q11EdgeS005G003082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dc1c884ca09de79a : q11EdgeS005G003082P08AtanP2 = N3.frac (175675334111733251057726913544550486557711441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanP2_exact : (q11EdgeS005G003082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G003082P08AtanP2 = N3.frac (175675334111733251057726913544550486557711441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc1c884ca09de79a
  have hBridge2 : q11EdgeS005G003082P08AtanP1 = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07d0b62a70b69746
  have hBridge3 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge10 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13254257207091359710729 : Int) * (13254257207091359710729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (175675334111733251057726913544550486557711441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P08AtanP1 * (q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (175675334111733251057726913544550486557711441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175675334111733251057726913544550486557711441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (175675334111733251057726913544550486557711441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P08AtanP1 * (q11EdgeS005G003082P08AtanDown ^ 2)) = q11EdgeS005G003082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P08AtanDown ^ 2) 1 q11EdgeS005G003082P08AtanP1 q11EdgeS005G003082P08AtanP2 q11EdgeS005G003082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8834dbff63252594 : q11EdgeS005G003082P08AtanP3 = N3.frac (2328446063258623033800085692867168866134611612806854007214013750489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanP3_exact : (q11EdgeS005G003082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G003082P08AtanP3 = N3.frac (2328446063258623033800085692867168866134611612806854007214013750489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8834dbff63252594
  have hBridge2 : q11EdgeS005G003082P08AtanP2 = N3.frac (175675334111733251057726913544550486557711441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc1c884ca09de79a
  have hBridge3 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge10 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175675334111733251057726913544550486557711441 : Int) * (13254257207091359710729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2328446063258623033800085692867168866134611612806854007214013750489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P08AtanP2 * (q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (2328446063258623033800085692867168866134611612806854007214013750489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2328446063258623033800085692867168866134611612806854007214013750489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2328446063258623033800085692867168866134611612806854007214013750489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P08AtanP2 * (q11EdgeS005G003082P08AtanDown ^ 2)) = q11EdgeS005G003082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P08AtanDown ^ 2) 2 q11EdgeS005G003082P08AtanP2 q11EdgeS005G003082P08AtanP3 q11EdgeS005G003082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2979633aa6184372 : q11EdgeS005G003082P08AtanP4 = N3.frac (30861823015269108409428377027385093656166450287422391265433970077663534799662703422296481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanP4_exact : (q11EdgeS005G003082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G003082P08AtanP4 = N3.frac (30861823015269108409428377027385093656166450287422391265433970077663534799662703422296481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2979633aa6184372
  have hBridge2 : q11EdgeS005G003082P08AtanP3 = N3.frac (2328446063258623033800085692867168866134611612806854007214013750489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8834dbff63252594
  have hBridge3 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge10 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2328446063258623033800085692867168866134611612806854007214013750489 : Int) * (13254257207091359710729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (30861823015269108409428377027385093656166450287422391265433970077663534799662703422296481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P08AtanP3 * (q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (30861823015269108409428377027385093656166450287422391265433970077663534799662703422296481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30861823015269108409428377027385093656166450287422391265433970077663534799662703422296481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (30861823015269108409428377027385093656166450287422391265433970077663534799662703422296481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P08AtanP3 * (q11EdgeS005G003082P08AtanDown ^ 2)) = q11EdgeS005G003082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P08AtanDown ^ 2) 3 q11EdgeS005G003082P08AtanP3 q11EdgeS005G003082P08AtanP4 q11EdgeS005G003082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1785439059038fe1 : q11EdgeS005G003082P08AtanP5 = N3.frac (409050540124108578403374953259907231778080004781389390768385716457541759602470070207565507336419691833034644649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanP5_exact : (q11EdgeS005G003082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G003082P08AtanP5 = N3.frac (409050540124108578403374953259907231778080004781389390768385716457541759602470070207565507336419691833034644649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1785439059038fe1
  have hBridge2 : q11EdgeS005G003082P08AtanP4 = N3.frac (30861823015269108409428377027385093656166450287422391265433970077663534799662703422296481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2979633aa6184372
  have hBridge3 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge10 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30861823015269108409428377027385093656166450287422391265433970077663534799662703422296481 : Int) * (13254257207091359710729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (409050540124108578403374953259907231778080004781389390768385716457541759602470070207565507336419691833034644649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P08AtanP4 * (q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (409050540124108578403374953259907231778080004781389390768385716457541759602470070207565507336419691833034644649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (409050540124108578403374953259907231778080004781389390768385716457541759602470070207565507336419691833034644649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (409050540124108578403374953259907231778080004781389390768385716457541759602470070207565507336419691833034644649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P08AtanP4 * (q11EdgeS005G003082P08AtanDown ^ 2)) = q11EdgeS005G003082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P08AtanDown ^ 2) 4 q11EdgeS005G003082P08AtanP4 q11EdgeS005G003082P08AtanP5 q11EdgeS005G003082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2ab4e214c5de3beb : q11EdgeS005G003082P08AtanP6 = N3.frac (5421661069504579538772736794850333323353185348244945337625062321736540638808356812818140435186395579792291909852097604244367947739121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanP6_exact : (q11EdgeS005G003082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G003082P08AtanP6 = N3.frac (5421661069504579538772736794850333323353185348244945337625062321736540638808356812818140435186395579792291909852097604244367947739121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2ab4e214c5de3beb
  have hBridge2 : q11EdgeS005G003082P08AtanP5 = N3.frac (409050540124108578403374953259907231778080004781389390768385716457541759602470070207565507336419691833034644649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1785439059038fe1
  have hBridge3 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115127134973 : Int) * (-115127134973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13254257207091359710729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P08AtanDown ^ 2) = (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanDown) := pow_two q11EdgeS005G003082P08AtanDown
  have hBridge10 : (q11EdgeS005G003082P08AtanDown ^ 2) = N3.frac (13254257207091359710729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (409050540124108578403374953259907231778080004781389390768385716457541759602470070207565507336419691833034644649 : Int) * (13254257207091359710729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5421661069504579538772736794850333323353185348244945337625062321736540638808356812818140435186395579792291909852097604244367947739121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P08AtanP5 * (q11EdgeS005G003082P08AtanDown ^ 2)) = N3.frac (5421661069504579538772736794850333323353185348244945337625062321736540638808356812818140435186395579792291909852097604244367947739121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5421661069504579538772736794850333323353185348244945337625062321736540638808356812818140435186395579792291909852097604244367947739121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5421661069504579538772736794850333323353185348244945337625062321736540638808356812818140435186395579792291909852097604244367947739121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P08AtanP5 * (q11EdgeS005G003082P08AtanDown ^ 2)) = q11EdgeS005G003082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P08AtanDown ^ 2) 5 q11EdgeS005G003082P08AtanP5 q11EdgeS005G003082P08AtanP6 q11EdgeS005G003082P08AtanP5_exact hBridge19
def q11EdgeS005G003082P08AtanSeries : QI := ⟨((-16130303693678493766404105287553860500146546881959945323809750297851069847236147100178486684153184292590900111657677085068158738530338138209854334325402784080917 : Rat) / (45045 * 2 ^ 520)), ((-16130303693533549033436435294580059265447143075208047288243226081274909232485910280904869929691744373196240024079048824726461807563810175930667346534414448483307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G003082P08AtanShifted : QI := ⟨((2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G003082P08AtanPositive : QI := ⟨((2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G003082P08AtanValue : QI := ⟨((154647745913 : Rat) / 1099511627776), ((154647745915 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1b59780ade5798fa : q11EdgeS005G003082P08AtanSeries.lo = N3.frac (-16130303693678493766404105287553860500146546881959945323809750297851069847236147100178486684153184292590900111657677085068158738530338138209854334325402784080917) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b34ab21863cd060 : q11EdgeS005G003082P08AtanSeries.hi = N3.frac (-16130303693533549033436435294580059265447143075208047288243226081274909232485910280904869929691744373196240024079048824726461807563810175930667346534414448483307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanSeries_exact : atser q11EdgeS005G003082P08AtanRatio = q11EdgeS005G003082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082P08AtanRatio q11EdgeS005G003082P08AtanDown q11EdgeS005G003082P08AtanUp q11EdgeS005G003082P08AtanH0 q11EdgeS005G003082P08AtanP6 q11EdgeS005G003082P08AtanSeries
    q11EdgeS005G003082P08AtanDown_exact q11EdgeS005G003082P08AtanUp_exact q11EdgeS005G003082P08AtanH0_exact q11EdgeS005G003082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P08AtanDown = N3.frac (-115127134973) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P08AtanUp = N3.frac (-28781783743) (274877906944) := by simp only [q11EdgeS005G003082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P08AtanH0 = N3.frac (8915010144173837369911505476531391332575157309656789072109764555748939450740623778104163471493162963040912707324804804131853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca08454fdd08f721
  have hBridge7 : q11EdgeS005G003082P08AtanP6 = N3.frac (5421661069504579538772736794850333323353185348244945337625062321736540638808356812818140435186395579792291909852097604244367947739121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2ab4e214c5de3beb
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-115127134973 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-115127134973 : Int) * (8915010144173837369911505476531391332575157309656789072109764555748939450740623778104163471493162963040912707324804804131853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1026359576153965564461153220062258173816862467255564711810572293880959535247020278516011230035849610292695767777293648436166668419594969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanH0) = N3.frac (-1026359576153965564461153220062258173816862467255564711810572293880959535247020278516011230035849610292695767777293648436166668419594969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G003082P08AtanDown) = N3.frac (115127134973) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-115127134973) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (115127134973 : Int) * (5421661069504579538772736794850333323353185348244945337625062321736540638808356812818140435186395579792291909852097604244367947739121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (624180305726713262801902955753337735851721822536881830549767605182099465870189336669658150384573122328117782010558389351011286394436793559378733 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G003082P08AtanDown) * q11EdgeS005G003082P08AtanP6) = N3.frac (624180305726713262801902955753337735851721822536881830549767605182099465870189336669658150384573122328117782010558389351011286394436793559378733) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (624180305726713262801902955753337735851721822536881830549767605182099465870189336669658150384573122328117782010558389351011286394436793559378733 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (624180305726713262801902955753337735851721822536881830549767605182099465870189336669658150384573122328117782010558389351011286394436793559378733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G003082P08AtanDown) * q11EdgeS005G003082P08AtanP6) / (13 : Rat)) = N3.frac (624180305726713262801902955753337735851721822536881830549767605182099465870189336669658150384573122328117782010558389351011286394436793559378733) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1026359576153965564461153220062258173816862467255564711810572293880959535247020278516011230035849610292695767777293648436166668419594969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (624180305726713262801902955753337735851721822536881830549767605182099465870189336669658150384573122328117782010558389351011286394436793559378733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16130303693678493766404105287553860500146546881959945323809750297851069847236147100178486684153184292590900111657677085068158738530338138209854334325402784080917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanH0) - (((-q11EdgeS005G003082P08AtanDown) * q11EdgeS005G003082P08AtanP6) / (13 : Rat))) = N3.frac (-16130303693678493766404105287553860500146546881959945323809750297851069847236147100178486684153184292590900111657677085068158738530338138209854334325402784080917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1026359576153965564461153220062258173816862467255564711810572293880959535247020278516011230035849610292695767777293648436166668419594969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (624180305726713262801902955753337735851721822536881830549767605182099465870189336669658150384573122328117782010558389351011286394436793559378733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16130303693674168196885419164642643312663176251450492891579569706765359957732235150880006272050063561608735019919943228838825568892135629995140887346036289461227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanH0) + (((-q11EdgeS005G003082P08AtanDown) * q11EdgeS005G003082P08AtanP6) / (13 : Rat))) = N3.frac (-16130303693674168196885419164642643312663176251450492891579569706765359957732235150880006272050063561608735019919943228838825568892135629995140887346036289461227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-28781783743 : Int) * 1099511627776 - (-115127134973 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G003082P08AtanUp - q11EdgeS005G003082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-16130303693674168196885419164642643312663176251450492891579569706765359957732235150880006272050063561608735019919943228838825568892135629995140887346036289461227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16130303693533549033436435294580059265447143075208047288243226081274909232485910280904869929691744373196240024079048824726461807563810175930667346534414448483307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanH0) + (((-q11EdgeS005G003082P08AtanDown) * q11EdgeS005G003082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P08AtanUp - q11EdgeS005G003082P08AtanDown)) = N3.frac (-16130303693533549033436435294580059265447143075208047288243226081274909232485910280904869929691744373196240024079048824726461807563810175930667346534414448483307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G003082P08AtanSeries.lo = N3.frac (-16130303693678493766404105287553860500146546881959945323809750297851069847236147100178486684153184292590900111657677085068158738530338138209854334325402784080917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b59780ade5798fa
  have hBridge53 : q11EdgeS005G003082P08AtanSeries.hi = N3.frac (-16130303693533549033436435294580059265447143075208047288243226081274909232485910280904869929691744373196240024079048824726461807563810175930667346534414448483307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b34ab21863cd060
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-16130303693678493766404105287553860500146546881959945323809750297851069847236147100178486684153184292590900111657677085068158738530338138209854334325402784080917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16130303693678493766404105287553860500146546881959945323809750297851069847236147100178486684153184292590900111657677085068158738530338138209854334325402784080917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanH0) - (((-q11EdgeS005G003082P08AtanDown) * q11EdgeS005G003082P08AtanP6) / (13 : Rat))) = q11EdgeS005G003082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-16130303693533549033436435294580059265447143075208047288243226081274909232485910280904869929691744373196240024079048824726461807563810175930667346534414448483307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16130303693533549033436435294580059265447143075208047288243226081274909232485910280904869929691744373196240024079048824726461807563810175930667346534414448483307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G003082P08AtanDown * q11EdgeS005G003082P08AtanH0) + (((-q11EdgeS005G003082P08AtanDown) * q11EdgeS005G003082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P08AtanUp - q11EdgeS005G003082P08AtanDown)) = q11EdgeS005G003082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d3b7ed06d31042e0 : q11EdgeS005G003082P08AtanShifted.lo = N3.frac (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50cf2bea767682bb : q11EdgeS005G003082P08AtanShifted.hi = N3.frac (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanShifted_exact : atanS q11EdgeS005G003082P08AtanReduced = q11EdgeS005G003082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082P08AtanReduced q11EdgeS005G003082P08AtanRatio q11EdgeS005G003082P08AtanIndex q11EdgeS005G003082P08AtanSeries q11EdgeS005G003082P08AtanShifted
    q11EdgeS005G003082P08AtanIndex_exact q11EdgeS005G003082P08AtanRatio_exact q11EdgeS005G003082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P08AtanSeries.lo = N3.frac (-16130303693678493766404105287553860500146546881959945323809750297851069847236147100178486684153184292590900111657677085068158738530338138209854334325402784080917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b59780ade5798fa
  have hBridge9 : q11EdgeS005G003082P08AtanSeries.hi = N3.frac (-16130303693533549033436435294580059265447143075208047288243226081274909232485910280904869929691744373196240024079048824726461807563810175930667346534414448483307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b34ab21863cd060
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16130303693678493766404105287553860500146546881959945323809750297851069847236147100178486684153184292590900111657677085068158738530338138209854334325402784080917 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G003082P08AtanSeries.lo) = N3.frac (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16130303693533549033436435294580059265447143075208047288243226081274909232485910280904869929691744373196240024079048824726461807563810175930667346534414448483307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G003082P08AtanSeries.hi) = N3.frac (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082P08AtanShifted.lo = N3.frac (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3b7ed06d31042e0
  have hBridge21 : q11EdgeS005G003082P08AtanShifted.hi = N3.frac (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50cf2bea767682bb
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G003082P08AtanSeries.lo) = q11EdgeS005G003082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G003082P08AtanSeries.hi) = q11EdgeS005G003082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_87b7bff1695577ce : q11EdgeS005G003082P08AtanPositive.lo = N3.frac (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12d2455940ca908b : q11EdgeS005G003082P08AtanPositive.hi = N3.frac (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P08AtanPositive_exact : atanP q11EdgeS005G003082P08AtanMagnitude = q11EdgeS005G003082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082P08AtanMagnitude q11EdgeS005G003082P08AtanReduced q11EdgeS005G003082P08AtanShifted q11EdgeS005G003082P08AtanPositive
    q11EdgeS005G003082P08AtanReduced_exact q11EdgeS005G003082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P08AtanMagnitude = N3.frac (1297489583017183781399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1297489583017183781399 : Int) * 1 ≤ (1 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G003082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P08AtanShifted.lo = N3.frac (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3b7ed06d31042e0
  have hBridge10 : q11EdgeS005G003082P08AtanShifted.hi = N3.frac (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50cf2bea767682bb
  have hBridge11 : q11EdgeS005G003082P08AtanPositive.lo = N3.frac (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87b7bff1695577ce
  have hBridge12 : q11EdgeS005G003082P08AtanPositive.hi = N3.frac (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12d2455940ca908b
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G003082P08AtanShifted.lo = q11EdgeS005G003082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G003082P08AtanShifted.hi = q11EdgeS005G003082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G003082P08AtanValue_exact : atanI q11EdgeS005G003082P08AtanArgument = q11EdgeS005G003082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082P08AtanArgument q11EdgeS005G003082P08AtanMagnitude q11EdgeS005G003082P08AtanPositive q11EdgeS005G003082P08AtanValue
    q11EdgeS005G003082P08AtanMagnitude_exact q11EdgeS005G003082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P08AtanArgument = N3.frac (1297489583017183781399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9163955391050000000000 ≤ (1297489583017183781399 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P08AtanPositive.lo = N3.frac (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87b7bff1695577ce
  have hBridge10 : q11EdgeS005G003082P08AtanPositive.hi = N3.frac (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12d2455940ca908b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (154647745913 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6162239753192727513069702140286606487342511064779723801078673856846784918006513664924870655365451662305889420758692808007462901057763176657096554609664768516075137647062810624 rfl
  have hInt13 : (2073901811563095280963466651281514206631807047871164677728037363510848684352463169893241395485565205105479055148182080447302312026233273900058456303605575883747362299360315899 : Int) * 1099511627776 < ((154647745913 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8582748240075443540404710849073313893817353031621261543148812110742249767898342867546819475516583613580279647893901531853556231053177576351621797916679423483924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G003082P08AtanPositive.lo) = N3.frac (154647745913) 1099511627776 := root129_rdn_cert (154647745913 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((154647745915 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6615808623979881014876674468735003845644878875844789219933180724575948095694889136484610395364316018592453209362528563780158021764886529755875217561893083127606546583789764607 rfl
  have hInt17 : (2073901811576918287905919540111163612045507488110739052216717814872611284957131827748526043156080965170798191442759057296920197931800177732443438197186543960276616936541910533 : Int) * 1099511627776 ≤ (154647745915 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8129179369288290038597738520624916535514985220556196124294305243013086590209967395987079735517719257293715859290065776080861110346054223252843134964451108872393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G003082P08AtanPositive.hi) = N3.frac (154647745915) 1099511627776 := root129_rup_cert (154647745915 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082P08AtanValue.lo = N3.frac (154647745913) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082P08AtanValue.hi = N3.frac (154647745915) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (154647745913 : Int) * 1099511627776 = (154647745913 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082P08AtanPositive.lo) = q11EdgeS005G003082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (154647745915 : Int) * 1099511627776 = (154647745915 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082P08AtanPositive.hi) = q11EdgeS005G003082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082P08 : EV := ⟨⟨((2481106167 : Rat) / 137438953472), ((4962212335 : Rat) / 274877906944)⟩, ⟨((265490022195 : Rat) / 2199023255552), ((132745011101 : Rat) / 1099511627776)⟩, ⟨((154647745913 : Rat) / 1099511627776), ((154647745915 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G003082P08AtU_exact : edge q11EdgeS005G003082P08U q11EdgeS005G003082Y = q11EdgeS005G003082P08 := by
  refine q11Edge082_exact q11EdgeS005G003082P08U q11EdgeS005G003082Y q11EdgeS005G003082P08LogArgument q11EdgeS005G003082P08AtanArgument q11EdgeS005G003082P08LogValue q11EdgeS005G003082P08AtanValue q11EdgeS005G003082P08
    q11EdgeS005G003082P08LogArgument_exact q11EdgeS005G003082P08AtanArgument_exact q11EdgeS005G003082P08LogValue_exact q11EdgeS005G003082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P08U = N3.frac (1297489583017183781399) (8202764188675058005000) := by simp only [q11EdgeS005G003082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 8202764188675058005000 ≤ (1297489583017183781399 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082P08LogValue.lo = N3.frac (265490022195) (1099511627776) := by simp only [q11EdgeS005G003082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082P08LogValue.hi = N3.frac (132745011101) (549755813888) := by simp only [q11EdgeS005G003082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (265490022195 : Int) * (2199023255552 : Int) = (265490022195 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.lo) = N3.frac (265490022195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (132745011101 : Int) * (1099511627776 : Int) = (132745011101 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.hi) = N3.frac (132745011101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082P08AtanValue.lo = N3.frac (154647745913) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082P08AtanValue.hi = N3.frac (154647745915) (1099511627776) := by simp only [q11EdgeS005G003082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((265490022195 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1933533233357 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1933533233357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1297489583017183781399 : Int) * (-1933533233357 : Int) * (18038069210705586023617538293760000 : Int) = (-2508739228698241032540708342926443 : Int) * 8202764188675058005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2508739228698241032540708342926443) (18038069210705586023617538293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (154647745913 : Int) * (14092241570863739080951201792 : Int) = (2214351632614323366060390625 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082P08AtanValue.lo) = N3.frac (2214351632614323366060390625) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-2508739228698241032540708342926443 : Int) * 14092241570863739080951201792 + (2214351632614323366060390625 : Int) * 18038069210705586023617538293760000) * (18038069210705586023617538293760000 : Int) = (325630861048092876016591657073557 : Int) * 18038069210705586023617538293760000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P08AtanValue.lo)) = N3.frac (325630861048092876016591657073557) (18038069210705586023617538293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((132745011101 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-966766616675 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.hi) - (1 : Rat)) = N3.frac (-966766616675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1297489583017183781399 : Int) * (-966766616675 : Int) * (360761384214111720472350765875200 : Int) = (-50174784573783172109191761129133 : Int) * 8202764188675058005000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.hi) - (1 : Rat))) = N3.frac (-50174784573783172109191761129133) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (154647745915 : Int) * (14092241570863739080951201792 : Int) = (2214351632642960726657421875 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082P08AtanValue.hi) = N3.frac (2214351632642960726657421875) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-50174784573783172109191761129133 : Int) * 14092241570863739080951201792 + (2214351632642960726657421875 : Int) * 360761384214111720472350765875200) * (360761384214111720472350765875200 : Int) = (6512617221876622493238238870867 : Int) * 360761384214111720472350765875200 * 14092241570863739080951201792 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P08AtanValue.hi)) = N3.frac (6512617221876622493238238870867) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18038069210705586023617538293760000 : Nat) := by decide +kernel
  have hInt79 : (19848849336 : Int) * 18038069210705586023617538293760000 ≤ (325630861048092876016591657073557 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (325630861048092876016591657073557 : Int) * 1099511627776 < ((19848849336 : Int)+1) * 18038069210705586023617538293760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P08AtanValue.lo))) = N3.frac (19848849336) 1099511627776 := root129_rdn_cert (19848849336 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (360761384214111720472350765875200 : Nat) := by decide +kernel
  have hInt83 : ((19848849340 : Int)-1) * 360761384214111720472350765875200 < (6512617221876622493238238870867 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (6512617221876622493238238870867 : Int) * 1099511627776 ≤ (19848849340 : Int) * 360761384214111720472350765875200 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P08AtanValue.hi))) = N3.frac (19848849340) 1099511627776 := root129_rup_cert (19848849340 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082P08.g.lo = N3.frac (2481106167) (137438953472) := by simp only [q11EdgeS005G003082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (19848849336 : Int) * 137438953472 = (2481106167 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P08AtanValue.lo))) = q11EdgeS005G003082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082P08.g.hi = N3.frac (4962212335) (274877906944) := by simp only [q11EdgeS005G003082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (19848849340 : Int) * 274877906944 = (4962212335 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P08AtanValue.hi))) = q11EdgeS005G003082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082P08.l.lo = N3.frac (265490022195) (2199023255552) := by simp only [q11EdgeS005G003082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (265490022195 : Int) * 2199023255552 = (265490022195 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.lo) = q11EdgeS005G003082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082P08.l.hi = N3.frac (132745011101) (1099511627776) := by simp only [q11EdgeS005G003082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (132745011101 : Int) * 1099511627776 = (132745011101 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P08LogValue.hi) = q11EdgeS005G003082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082P08.a.lo = N3.frac (154647745913) (1099511627776) := by simp only [q11EdgeS005G003082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (154647745913 : Int) * 1099511627776 = (154647745913 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082P08AtanValue.lo = q11EdgeS005G003082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082P08.a.hi = N3.frac (154647745915) (1099511627776) := by simp only [q11EdgeS005G003082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (154647745915 : Int) * 1099511627776 = (154647745915 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082P08AtanValue.hi = q11EdgeS005G003082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082P08_exact : edge (q11EdgeS005G003082X - pinnedEdge 8) q11EdgeS005G003082Y = q11EdgeS005G003082P08 := by
  rw [q11EdgeS005G003082P08U_exact]
  exact q11EdgeS005G003082P08AtU_exact

end Li2Lean.P0.Q11Data
end
