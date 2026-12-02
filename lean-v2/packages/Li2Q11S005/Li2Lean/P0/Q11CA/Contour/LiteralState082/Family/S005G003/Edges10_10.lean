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

def q11EdgeS005G003082F01U : Rat := ((23855091101873593295149 : Rat) / 8202764188675058005000)
def q11EdgeS005G003082F01LogArgument : Rat := ((653043449887843045903870017983427287826932201 : Rat) / 67285340335009982600929153190114580025000000)
def q11EdgeS005G003082F01AtanArgument : Rat := ((23855091101873593295149 : Rat) / 9163955391050000000000)
theorem q11EdgeS005G003082F01U_exact : q11EdgeS005G003082X + frequencyEdge 1 = q11EdgeS005G003082F01U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 2 + (3 : Int) * 8202764188675058005000) * (8202764188675058005000 : Int) = (23855091101873593295149 : Int) * 8202764188675058005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X + frequencyEdge 1) = N3.frac (23855091101873593295149) (8202764188675058005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082F01U = N3.frac (23855091101873593295149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23855091101873593295149 : Int) * 8202764188675058005000 = (23855091101873593295149 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X + frequencyEdge 1) = q11EdgeS005G003082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082F01LogArgument_exact : q11EdgeS005G003082F01U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082F01LogArgument := by
  have hBridge1 : q11EdgeS005G003082F01U = N3.frac (23855091101873593295149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23855091101873593295149 : Int) * (23855091101873593295149 : Int) * (67285340335009982600929153190114580025000000 : Int) = (569065371478688687483767517983427287826932201 : Int) * 8202764188675058005000 * 8202764188675058005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F01U * q11EdgeS005G003082F01U) = N3.frac (569065371478688687483767517983427287826932201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01U ^ 2) = (q11EdgeS005G003082F01U * q11EdgeS005G003082F01U) := pow_two q11EdgeS005G003082F01U
  have hBridge8 : (q11EdgeS005G003082F01U ^ 2) = N3.frac (569065371478688687483767517983427287826932201) (67285340335009982600929153190114580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((569065371478688687483767517983427287826932201 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 67285340335009982600929153190114580025000000) * (67285340335009982600929153190114580025000000 : Int) = (653043449887843045903870017983427287826932201 : Int) * 67285340335009982600929153190114580025000000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082F01U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (653043449887843045903870017983427287826932201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082F01LogArgument = N3.frac (653043449887843045903870017983427287826932201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (653043449887843045903870017983427287826932201 : Int) * 67285340335009982600929153190114580025000000 = (653043449887843045903870017983427287826932201 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082F01U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082F01AtanArgument_exact : q11EdgeS005G003082F01U / q11EdgeS005G003082Y = q11EdgeS005G003082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G003082F01U = N3.frac (23855091101873593295149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (23855091101873593295149 : Int) * 1640552837735011601 * (9163955391050000000000 : Int) = (23855091101873593295149 : Int) * 8202764188675058005000 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F01U / q11EdgeS005G003082Y) = N3.frac (23855091101873593295149) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082F01AtanArgument = N3.frac (23855091101873593295149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (23855091101873593295149 : Int) * 9163955391050000000000 = (23855091101873593295149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082F01U / q11EdgeS005G003082Y) = q11EdgeS005G003082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082F01LogK : Int := 3
def q11EdgeS005G003082F01LogDown : Rat := ((1333925159291 : Rat) / 1099511627776)
def q11EdgeS005G003082F01LogUp : Rat := ((333481289823 : Rat) / 274877906944)
def q11EdgeS005G003082F01LogY : Rat := ((234413531515 : Rat) / 2433436787067)
theorem q11EdgeS005G003082F01LogK_exact : logRed q11EdgeS005G003082F01LogArgument = q11EdgeS005G003082F01LogK := by
  have hBridge1 : q11EdgeS005G003082F01LogArgument = N3.frac (653043449887843045903870017983427287826932201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (67285340335009982600929153190114580025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (9911005508707463005942926186882243771907801 : Int) * 653043449887843045903870017983427287826932201 + (-96192085780326435277692005762002399887569074 : Int) * 67285340335009982600929153190114580025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082F01LogArgument.num = (653043449887843045903870017983427287826932201 : Int) ∧ q11EdgeS005G003082F01LogArgument.den = (67285340335009982600929153190114580025000000 : Nat) := N3.canonical hInt2 (9911005508707463005942926186882243771907801) (-96192085780326435277692005762002399887569074) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 653043449887843045903870017983427287826932201 := by decide +kernel
  have hInt6 : (653043449887843045903870017983427287826932201 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 653043449887843045903870017983427287826932201 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 67285340335009982600929153190114580025000000 := by decide +kernel
  have hInt9 : (67285340335009982600929153190114580025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 67285340335009982600929153190114580025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (538282722680079860807433225520916640200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (653043449887843045903870017983427287826932201 : Int) * 1 * (538282722680079860807433225520916640200000000 : Int) = (653043449887843045903870017983427287826932201 : Int) * 67285340335009982600929153190114580025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082F01LogArgument / pow2z (3 : Int)) = N3.frac (653043449887843045903870017983427287826932201) (538282722680079860807433225520916640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (538282722680079860807433225520916640200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (653043449887843045903870017983427287826932201 : Int) * 3 ≤ (4 : Int) * 538282722680079860807433225520916640200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (538282722680079860807433225520916640200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 538282722680079860807433225520916640200000000 ≤ (653043449887843045903870017983427287826932201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 145 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 653043449887843045903870017983427287826932201 : Int) - (Nat.log2 67285340335009982600929153190114580025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082F01LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G003082F01LogDown_exact : rdn (q11EdgeS005G003082F01LogArgument / pow2z q11EdgeS005G003082F01LogK) = q11EdgeS005G003082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G003082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G003082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F01LogArgument = N3.frac (653043449887843045903870017983427287826932201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (538282722680079860807433225520916640200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (653043449887843045903870017983427287826932201 : Int) * 1 * (538282722680079860807433225520916640200000000 : Int) = (653043449887843045903870017983427287826932201 : Int) * 67285340335009982600929153190114580025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F01LogArgument / pow2z q11EdgeS005G003082F01LogK) = N3.frac (653043449887843045903870017983427287826932201) (538282722680079860807433225520916640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (538282722680079860807433225520916640200000000 : Nat) := by decide +kernel
  have hInt17 : (1333925159291 : Int) * 538282722680079860807433225520916640200000000 ≤ (653043449887843045903870017983427287826932201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (653043449887843045903870017983427287826932201 : Int) * 1099511627776 < ((1333925159291 : Int)+1) * 538282722680079860807433225520916640200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082F01LogArgument / pow2z q11EdgeS005G003082F01LogK)) = N3.frac (1333925159291) 1099511627776 := root129_rdn_cert (1333925159291 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082F01LogDown = N3.frac (1333925159291) (1099511627776) := by simp only [q11EdgeS005G003082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1333925159291 : Int) * 1099511627776 = (1333925159291 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082F01LogArgument / pow2z q11EdgeS005G003082F01LogK)) = q11EdgeS005G003082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082F01LogUp_exact : rup (q11EdgeS005G003082F01LogArgument / pow2z q11EdgeS005G003082F01LogK) = q11EdgeS005G003082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G003082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G003082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F01LogArgument = N3.frac (653043449887843045903870017983427287826932201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (538282722680079860807433225520916640200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (653043449887843045903870017983427287826932201 : Int) * 1 * (538282722680079860807433225520916640200000000 : Int) = (653043449887843045903870017983427287826932201 : Int) * 67285340335009982600929153190114580025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F01LogArgument / pow2z q11EdgeS005G003082F01LogK) = N3.frac (653043449887843045903870017983427287826932201) (538282722680079860807433225520916640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (538282722680079860807433225520916640200000000 : Nat) := by decide +kernel
  have hInt17 : ((1333925159292 : Int)-1) * 538282722680079860807433225520916640200000000 < (653043449887843045903870017983427287826932201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (653043449887843045903870017983427287826932201 : Int) * 1099511627776 ≤ (1333925159292 : Int) * 538282722680079860807433225520916640200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082F01LogArgument / pow2z q11EdgeS005G003082F01LogK)) = N3.frac (1333925159292) 1099511627776 := root129_rup_cert (1333925159292 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082F01LogUp = N3.frac (333481289823) (274877906944) := by simp only [q11EdgeS005G003082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1333925159292 : Int) * 274877906944 = (333481289823 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082F01LogArgument / pow2z q11EdgeS005G003082F01LogK)) = q11EdgeS005G003082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082F01LogY_exact : logCoordinate q11EdgeS005G003082F01LogDown = q11EdgeS005G003082F01LogY := by
  have hBridge1 : q11EdgeS005G003082F01LogDown = N3.frac (1333925159291) (1099511627776) := by simp only [q11EdgeS005G003082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1333925159291 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (234413531515 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082F01LogDown - (1 : Rat)) = N3.frac (234413531515) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1333925159291 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2433436787067 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082F01LogDown + (1 : Rat)) = N3.frac (2433436787067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (234413531515 : Int) * 1099511627776 * (2433436787067 : Int) = (234413531515 : Int) * 1099511627776 * (2433436787067 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082F01LogDown - (1 : Rat)) / (q11EdgeS005G003082F01LogDown + (1 : Rat))) = N3.frac (234413531515) (2433436787067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082F01LogDown = ((q11EdgeS005G003082F01LogDown - (1 : Rat)) / (q11EdgeS005G003082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082F01LogDown = N3.frac (234413531515) (2433436787067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (234413531515 : Int) * 2433436787067 = (234413531515 : Int) * 2433436787067 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082F01LogDown = q11EdgeS005G003082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082F01LogH0 : Rat := ((187464458509037611259764756508179110218836499190551613378454022482535608991229490495245049905599132122911296482502457446228116 : Rat) / 186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191)
def q11EdgeS005G003082F01LogH1 : Rat := ((10578793539782031604112883346078840759991691894383720553576264405179934014434747832948046169343878693 : Rat) / 31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119)
def q11EdgeS005G003082F01LogH2 : Rat := ((5365124245209553749932876883105095748249487054807196301804578144383806123296 : Rat) / 26647709768597225538669185185223320871523704484319266635692356169280448308355)
def q11EdgeS005G003082F01LogH3 : Rat := ((129508583512098109772292388252851421551670140845677 : Rat) / 900014998735923785115242576064596155342225595261439)
def q11EdgeS005G003082F01LogH4 : Rat := ((2430826218406541035809052 : Rat) / 21712586854386867627695793)
def q11EdgeS005G003082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082F01LogP1 : Rat := ((54949703757333898195225 : Rat) / 5921614596650963898462489)
def q11EdgeS005G003082F01LogP2 : Rat := ((3019469943018755128874332891925424512212800625 : Rat) / 35065519431269757861632827638880369688658140075121)
def q11EdgeS005G003082F01LogP3 : Rat := ((165918978873054460191079045218160526320999377106974278224830252015625 : Rat) / 207644491703355004197422222222519383414470424553137142615784593526860636169)
def q11EdgeS005G003082F01LogP4 : Rat := ((9117198736793684344826630937549266259653776826342682088107686083130013723133124106000390625 : Rat) / 1229590652984756962838574623221179624586103430985684665592163743687493960478018291022976275523164641)
def q11EdgeS005G003082F01LogP5 : Rat := ((500987369683551786980515066548619297196255327682343396822018272769351020220117748399820563941439550147832509765625 : Rat) / 7281161958620126921637527959322044745769060479188195652284753469647706803178618429295146208826822519529706554691563509651449)
def q11EdgeS005G003082F01LogP6 : Rat := ((27529107550277092308715130259162388451269275698927168611456424785814226452060845274574010578966470294760630345657700408909449375244140625 : Rat) / 43116234934744665172461463620523684054456660132182713375229219623484708727231425340810902296826858095272718659099781982685952095679618378403390996561)
theorem q11EdgeS005G003082F01LogH6_exact : hsum (q11EdgeS005G003082F01LogY ^ 2) 6 0 = q11EdgeS005G003082F01LogH6 := by
  have hBridge1 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge8 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082F01LogH5_exact : hsum (q11EdgeS005G003082F01LogY ^ 2) 5 1 = q11EdgeS005G003082F01LogH5 := by
  have hBridge1 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge8 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54949703757333898195225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5921614596650963898462489 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH6)) = q11EdgeS005G003082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F01LogY ^ 2) 5 0 q11EdgeS005G003082F01LogH6 q11EdgeS005G003082F01LogH5 q11EdgeS005G003082F01LogH6_exact hBridge32
theorem q11EdgeS005G003082F01LogH4_exact : hsum (q11EdgeS005G003082F01LogY ^ 2) 4 2 = q11EdgeS005G003082F01LogH4 := by
  have hBridge1 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge8 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F01LogH4 = N3.frac (2430826218406541035809052) (21712586854386867627695793) := by simp only [q11EdgeS005G003082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65137760563160602883087379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54949703757333898195225 : Int) * (1 : Int) * (65137760563160602883087379 : Int) = (54949703757333898195225 : Int) * 5921614596650963898462489 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH5) = N3.frac (54949703757333898195225) (65137760563160602883087379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65137760563160602883087379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21712586854386867627695793 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65137760563160602883087379 + (54949703757333898195225 : Int) * 9) * (21712586854386867627695793 : Int) = (2430826218406541035809052 : Int) * 9 * 65137760563160602883087379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH5)) = N3.frac (2430826218406541035809052) (21712586854386867627695793) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21712586854386867627695793 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21712586854386867627695793 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2430826218406541035809052 : Int) * 21712586854386867627695793 = (2430826218406541035809052 : Int) * 21712586854386867627695793 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH5)) = q11EdgeS005G003082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F01LogY ^ 2) 4 1 q11EdgeS005G003082F01LogH5 q11EdgeS005G003082F01LogH4 q11EdgeS005G003082F01LogH5_exact hBridge32
theorem q11EdgeS005G003082F01LogH3_exact : hsum (q11EdgeS005G003082F01LogY ^ 2) 3 3 = q11EdgeS005G003082F01LogH3 := by
  have hBridge1 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge8 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F01LogH3 = N3.frac (129508583512098109772292388252851421551670140845677) (900014998735923785115242576064596155342225595261439) := by simp only [q11EdgeS005G003082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F01LogH4 = N3.frac (2430826218406541035809052) (21712586854386867627695793) := by simp only [q11EdgeS005G003082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21712586854386867627695793 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (128573571247989112159320368009228022191746513608777 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54949703757333898195225 : Int) * (2430826218406541035809052 : Int) * (128573571247989112159320368009228022191746513608777 : Int) = (133573180586999658996002891946199908560518176700 : Int) * 5921614596650963898462489 * 21712586854386867627695793 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH4) = N3.frac (133573180586999658996002891946199908560518176700) (128573571247989112159320368009228022191746513608777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128573571247989112159320368009228022191746513608777 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (900014998735923785115242576064596155342225595261439 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 128573571247989112159320368009228022191746513608777 + (133573180586999658996002891946199908560518176700 : Int) * 7) * (900014998735923785115242576064596155342225595261439 : Int) = (129508583512098109772292388252851421551670140845677 : Int) * 7 * 128573571247989112159320368009228022191746513608777 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH4)) = N3.frac (129508583512098109772292388252851421551670140845677) (900014998735923785115242576064596155342225595261439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (900014998735923785115242576064596155342225595261439 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (900014998735923785115242576064596155342225595261439 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (129508583512098109772292388252851421551670140845677 : Int) * 900014998735923785115242576064596155342225595261439 = (129508583512098109772292388252851421551670140845677 : Int) * 900014998735923785115242576064596155342225595261439 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH4)) = q11EdgeS005G003082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F01LogY ^ 2) 3 2 q11EdgeS005G003082F01LogH4 q11EdgeS005G003082F01LogH3 q11EdgeS005G003082F01LogH4_exact hBridge32
theorem q11EdgeS005G003082F01LogH2_exact : hsum (q11EdgeS005G003082F01LogY ^ 2) 2 4 = q11EdgeS005G003082F01LogH2 := by
  have hBridge1 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge8 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F01LogH2 = N3.frac (5365124245209553749932876883105095748249487054807196301804578144383806123296) (26647709768597225538669185185223320871523704484319266635692356169280448308355) := by simp only [q11EdgeS005G003082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F01LogH3 = N3.frac (129508583512098109772292388252851421551670140845677) (900014998735923785115242576064596155342225595261439) := by simp only [q11EdgeS005G003082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (900014998735923785115242576064596155342225595261439 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5329541953719445107733837037044664174304740896863853327138471233856089661671 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54949703757333898195225 : Int) * (129508583512098109772292388252851421551670140845677 : Int) * (5329541953719445107733837037044664174304740896863853327138471233856089661671 : Int) = (7116458298021728439807969212086314788949231588668594933221382105543292325 : Int) * 5921614596650963898462489 * 900014998735923785115242576064596155342225595261439 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH3) = N3.frac (7116458298021728439807969212086314788949231588668594933221382105543292325) (5329541953719445107733837037044664174304740896863853327138471233856089661671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5329541953719445107733837037044664174304740896863853327138471233856089661671 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26647709768597225538669185185223320871523704484319266635692356169280448308355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5329541953719445107733837037044664174304740896863853327138471233856089661671 + (7116458298021728439807969212086314788949231588668594933221382105543292325 : Int) * 5) * (26647709768597225538669185185223320871523704484319266635692356169280448308355 : Int) = (5365124245209553749932876883105095748249487054807196301804578144383806123296 : Int) * 5 * 5329541953719445107733837037044664174304740896863853327138471233856089661671 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH3)) = N3.frac (5365124245209553749932876883105095748249487054807196301804578144383806123296) (26647709768597225538669185185223320871523704484319266635692356169280448308355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26647709768597225538669185185223320871523704484319266635692356169280448308355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26647709768597225538669185185223320871523704484319266635692356169280448308355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5365124245209553749932876883105095748249487054807196301804578144383806123296 : Int) * 26647709768597225538669185185223320871523704484319266635692356169280448308355 = (5365124245209553749932876883105095748249487054807196301804578144383806123296 : Int) * 26647709768597225538669185185223320871523704484319266635692356169280448308355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH3)) = q11EdgeS005G003082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F01LogY ^ 2) 2 3 q11EdgeS005G003082F01LogH3 q11EdgeS005G003082F01LogH2 q11EdgeS005G003082F01LogH3_exact hBridge32
theorem q11EdgeS005G003082F01LogH1_exact : hsum (q11EdgeS005G003082F01LogY ^ 2) 1 5 = q11EdgeS005G003082F01LogH1 := by
  have hBridge1 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge8 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F01LogH1 = N3.frac (10578793539782031604112883346078840759991691894383720553576264405179934014434747832948046169343878693) (31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119) := by simp only [q11EdgeS005G003082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F01LogH2 = N3.frac (5365124245209553749932876883105095748249487054807196301804578144383806123296) (26647709768597225538669185185223320871523704484319266635692356169280448308355) := by simp only [q11EdgeS005G003082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26647709768597225538669185185223320871523704484319266635692356169280448308355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54949703757333898195225 : Int) * (5365124245209553749932876883105095748249487054807196301804578144383806123296 : Int) * (31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 : Int) = (58962397579110922049522680742081749643918095950640636843307931409152352567258009751471367645692320 : Int) * 5921614596650963898462489 * 26647709768597225538669185185223320871523704484319266635692356169280448308355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH2) = N3.frac (58962397579110922049522680742081749643918095950640636843307931409152352567258009751471367645692320) (31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 + (58962397579110922049522680742081749643918095950640636843307931409152352567258009751471367645692320 : Int) * 3) * (31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 : Int) = (10578793539782031604112883346078840759991691894383720553576264405179934014434747832948046169343878693 : Int) * 3 * 31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH2)) = N3.frac (10578793539782031604112883346078840759991691894383720553576264405179934014434747832948046169343878693) (31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10578793539782031604112883346078840759991691894383720553576264405179934014434747832948046169343878693 : Int) * 31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 = (10578793539782031604112883346078840759991691894383720553576264405179934014434747832948046169343878693 : Int) * 31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH2)) = q11EdgeS005G003082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F01LogY ^ 2) 1 4 q11EdgeS005G003082F01LogH2 q11EdgeS005G003082F01LogH1 q11EdgeS005G003082F01LogH2_exact hBridge32
theorem q11EdgeS005G003082F01LogH0_exact : hsum (q11EdgeS005G003082F01LogY ^ 2) 0 6 = q11EdgeS005G003082F01LogH0 := by
  have hBridge1 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge8 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F01LogH0 = N3.frac (187464458509037611259764756508179110218836499190551613378454022482535608991229490495245049905599132122911296482502457446228116) (186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191) := by simp only [q11EdgeS005G003082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F01LogH1 = N3.frac (10578793539782031604112883346078840759991691894383720553576264405179934014434747832948046169343878693) (31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119) := by simp only [q11EdgeS005G003082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54949703757333898195225 : Int) * (10578793539782031604112883346078840759991691894383720553576264405179934014434747832948046169343878693 : Int) * (186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 : Int) = (581301571121020271068205552246628410763946891387924969812016761577801042978284143336297212377354121648828245418994031840925 : Int) * 5921614596650963898462489 * 31559493426608762046190081996010277031043321395299239750198869421312344985602469469589724405094559119 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH1) = N3.frac (581301571121020271068205552246628410763946891387924969812016761577801042978284143336297212377354121648828245418994031840925) (186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 + (581301571121020271068205552246628410763946891387924969812016761577801042978284143336297212377354121648828245418994031840925 : Int) * 1) * (186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 : Int) = (187464458509037611259764756508179110218836499190551613378454022482535608991229490495245049905599132122911296482502457446228116 : Int) * 1 * 186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH1)) = N3.frac (187464458509037611259764756508179110218836499190551613378454022482535608991229490495245049905599132122911296482502457446228116) (186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (187464458509037611259764756508179110218836499190551613378454022482535608991229490495245049905599132122911296482502457446228116 : Int) * 186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 = (187464458509037611259764756508179110218836499190551613378454022482535608991229490495245049905599132122911296482502457446228116 : Int) * 186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082F01LogY ^ 2) * q11EdgeS005G003082F01LogH1)) = q11EdgeS005G003082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F01LogY ^ 2) 0 5 q11EdgeS005G003082F01LogH1 q11EdgeS005G003082F01LogH0 q11EdgeS005G003082F01LogH1_exact hBridge32
theorem q11EdgeS005G003082F01LogP0_exact : (q11EdgeS005G003082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082F01LogP0 := by
  have hBridge1 : q11EdgeS005G003082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082F01LogP1_exact : (q11EdgeS005G003082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082F01LogP1 := by
  have hBridge1 : q11EdgeS005G003082F01LogP1 = N3.frac (54949703757333898195225) (5921614596650963898462489) := by simp only [q11EdgeS005G003082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge10 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (54949703757333898195225 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 1 * 5921614596650963898462489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F01LogP0 * (q11EdgeS005G003082F01LogY ^ 2)) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (54949703757333898195225 : Int) * 5921614596650963898462489 = (54949703757333898195225 : Int) * 5921614596650963898462489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F01LogP0 * (q11EdgeS005G003082F01LogY ^ 2)) = q11EdgeS005G003082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F01LogY ^ 2) 0 q11EdgeS005G003082F01LogP0 q11EdgeS005G003082F01LogP1 q11EdgeS005G003082F01LogP0_exact hBridge19
theorem q11EdgeS005G003082F01LogP2_exact : (q11EdgeS005G003082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082F01LogP2 := by
  have hBridge1 : q11EdgeS005G003082F01LogP2 = N3.frac (3019469943018755128874332891925424512212800625) (35065519431269757861632827638880369688658140075121) := by simp only [q11EdgeS005G003082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F01LogP1 = N3.frac (54949703757333898195225) (5921614596650963898462489) := by simp only [q11EdgeS005G003082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge10 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge9.trans hBridge8
  have hInt11 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35065519431269757861632827638880369688658140075121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54949703757333898195225 : Int) * (54949703757333898195225 : Int) * (35065519431269757861632827638880369688658140075121 : Int) = (3019469943018755128874332891925424512212800625 : Int) * 5921614596650963898462489 * 5921614596650963898462489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F01LogP1 * (q11EdgeS005G003082F01LogY ^ 2)) = N3.frac (3019469943018755128874332891925424512212800625) (35065519431269757861632827638880369688658140075121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35065519431269757861632827638880369688658140075121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (35065519431269757861632827638880369688658140075121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3019469943018755128874332891925424512212800625 : Int) * 35065519431269757861632827638880369688658140075121 = (3019469943018755128874332891925424512212800625 : Int) * 35065519431269757861632827638880369688658140075121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F01LogP1 * (q11EdgeS005G003082F01LogY ^ 2)) = q11EdgeS005G003082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F01LogY ^ 2) 1 q11EdgeS005G003082F01LogP1 q11EdgeS005G003082F01LogP2 q11EdgeS005G003082F01LogP1_exact hBridge19
theorem q11EdgeS005G003082F01LogP3_exact : (q11EdgeS005G003082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082F01LogP3 := by
  have hBridge1 : q11EdgeS005G003082F01LogP3 = N3.frac (165918978873054460191079045218160526320999377106974278224830252015625) (207644491703355004197422222222519383414470424553137142615784593526860636169) := by simp only [q11EdgeS005G003082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F01LogP2 = N3.frac (3019469943018755128874332891925424512212800625) (35065519431269757861632827638880369688658140075121) := by simp only [q11EdgeS005G003082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge10 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge9.trans hBridge8
  have hInt11 : (35065519431269757861632827638880369688658140075121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (207644491703355004197422222222519383414470424553137142615784593526860636169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3019469943018755128874332891925424512212800625 : Int) * (54949703757333898195225 : Int) * (207644491703355004197422222222519383414470424553137142615784593526860636169 : Int) = (165918978873054460191079045218160526320999377106974278224830252015625 : Int) * 35065519431269757861632827638880369688658140075121 * 5921614596650963898462489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F01LogP2 * (q11EdgeS005G003082F01LogY ^ 2)) = N3.frac (165918978873054460191079045218160526320999377106974278224830252015625) (207644491703355004197422222222519383414470424553137142615784593526860636169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (207644491703355004197422222222519383414470424553137142615784593526860636169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (207644491703355004197422222222519383414470424553137142615784593526860636169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (165918978873054460191079045218160526320999377106974278224830252015625 : Int) * 207644491703355004197422222222519383414470424553137142615784593526860636169 = (165918978873054460191079045218160526320999377106974278224830252015625 : Int) * 207644491703355004197422222222519383414470424553137142615784593526860636169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F01LogP2 * (q11EdgeS005G003082F01LogY ^ 2)) = q11EdgeS005G003082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F01LogY ^ 2) 2 q11EdgeS005G003082F01LogP2 q11EdgeS005G003082F01LogP3 q11EdgeS005G003082F01LogP2_exact hBridge19
theorem q11EdgeS005G003082F01LogP4_exact : (q11EdgeS005G003082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082F01LogP4 := by
  have hBridge1 : q11EdgeS005G003082F01LogP4 = N3.frac (9117198736793684344826630937549266259653776826342682088107686083130013723133124106000390625) (1229590652984756962838574623221179624586103430985684665592163743687493960478018291022976275523164641) := by simp only [q11EdgeS005G003082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F01LogP3 = N3.frac (165918978873054460191079045218160526320999377106974278224830252015625) (207644491703355004197422222222519383414470424553137142615784593526860636169) := by simp only [q11EdgeS005G003082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge10 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge9.trans hBridge8
  have hInt11 : (207644491703355004197422222222519383414470424553137142615784593526860636169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1229590652984756962838574623221179624586103430985684665592163743687493960478018291022976275523164641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (165918978873054460191079045218160526320999377106974278224830252015625 : Int) * (54949703757333898195225 : Int) * (1229590652984756962838574623221179624586103430985684665592163743687493960478018291022976275523164641 : Int) = (9117198736793684344826630937549266259653776826342682088107686083130013723133124106000390625 : Int) * 207644491703355004197422222222519383414470424553137142615784593526860636169 * 5921614596650963898462489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F01LogP3 * (q11EdgeS005G003082F01LogY ^ 2)) = N3.frac (9117198736793684344826630937549266259653776826342682088107686083130013723133124106000390625) (1229590652984756962838574623221179624586103430985684665592163743687493960478018291022976275523164641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1229590652984756962838574623221179624586103430985684665592163743687493960478018291022976275523164641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1229590652984756962838574623221179624586103430985684665592163743687493960478018291022976275523164641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9117198736793684344826630937549266259653776826342682088107686083130013723133124106000390625 : Int) * 1229590652984756962838574623221179624586103430985684665592163743687493960478018291022976275523164641 = (9117198736793684344826630937549266259653776826342682088107686083130013723133124106000390625 : Int) * 1229590652984756962838574623221179624586103430985684665592163743687493960478018291022976275523164641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F01LogP3 * (q11EdgeS005G003082F01LogY ^ 2)) = q11EdgeS005G003082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F01LogY ^ 2) 3 q11EdgeS005G003082F01LogP3 q11EdgeS005G003082F01LogP4 q11EdgeS005G003082F01LogP3_exact hBridge19
theorem q11EdgeS005G003082F01LogP5_exact : (q11EdgeS005G003082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082F01LogP5 := by
  have hBridge1 : q11EdgeS005G003082F01LogP5 = N3.frac (500987369683551786980515066548619297196255327682343396822018272769351020220117748399820563941439550147832509765625) (7281161958620126921637527959322044745769060479188195652284753469647706803178618429295146208826822519529706554691563509651449) := by simp only [q11EdgeS005G003082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F01LogP4 = N3.frac (9117198736793684344826630937549266259653776826342682088107686083130013723133124106000390625) (1229590652984756962838574623221179624586103430985684665592163743687493960478018291022976275523164641) := by simp only [q11EdgeS005G003082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge10 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge9.trans hBridge8
  have hInt11 : (1229590652984756962838574623221179624586103430985684665592163743687493960478018291022976275523164641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7281161958620126921637527959322044745769060479188195652284753469647706803178618429295146208826822519529706554691563509651449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9117198736793684344826630937549266259653776826342682088107686083130013723133124106000390625 : Int) * (54949703757333898195225 : Int) * (7281161958620126921637527959322044745769060479188195652284753469647706803178618429295146208826822519529706554691563509651449 : Int) = (500987369683551786980515066548619297196255327682343396822018272769351020220117748399820563941439550147832509765625 : Int) * 1229590652984756962838574623221179624586103430985684665592163743687493960478018291022976275523164641 * 5921614596650963898462489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F01LogP4 * (q11EdgeS005G003082F01LogY ^ 2)) = N3.frac (500987369683551786980515066548619297196255327682343396822018272769351020220117748399820563941439550147832509765625) (7281161958620126921637527959322044745769060479188195652284753469647706803178618429295146208826822519529706554691563509651449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7281161958620126921637527959322044745769060479188195652284753469647706803178618429295146208826822519529706554691563509651449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7281161958620126921637527959322044745769060479188195652284753469647706803178618429295146208826822519529706554691563509651449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (500987369683551786980515066548619297196255327682343396822018272769351020220117748399820563941439550147832509765625 : Int) * 7281161958620126921637527959322044745769060479188195652284753469647706803178618429295146208826822519529706554691563509651449 = (500987369683551786980515066548619297196255327682343396822018272769351020220117748399820563941439550147832509765625 : Int) * 7281161958620126921637527959322044745769060479188195652284753469647706803178618429295146208826822519529706554691563509651449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F01LogP4 * (q11EdgeS005G003082F01LogY ^ 2)) = q11EdgeS005G003082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F01LogY ^ 2) 4 q11EdgeS005G003082F01LogP4 q11EdgeS005G003082F01LogP5 q11EdgeS005G003082F01LogP4_exact hBridge19
theorem q11EdgeS005G003082F01LogP6_exact : (q11EdgeS005G003082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082F01LogP6 := by
  have hBridge1 : q11EdgeS005G003082F01LogP6 = N3.frac (27529107550277092308715130259162388451269275698927168611456424785814226452060845274574010578966470294760630345657700408909449375244140625) (43116234934744665172461463620523684054456660132182713375229219623484708727231425340810902296826858095272718659099781982685952095679618378403390996561) := by simp only [q11EdgeS005G003082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F01LogP5 = N3.frac (500987369683551786980515066548619297196255327682343396822018272769351020220117748399820563941439550147832509765625) (7281161958620126921637527959322044745769060479188195652284753469647706803178618429295146208826822519529706554691563509651449) := by simp only [q11EdgeS005G003082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge10 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge9.trans hBridge8
  have hInt11 : (7281161958620126921637527959322044745769060479188195652284753469647706803178618429295146208826822519529706554691563509651449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (43116234934744665172461463620523684054456660132182713375229219623484708727231425340810902296826858095272718659099781982685952095679618378403390996561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (500987369683551786980515066548619297196255327682343396822018272769351020220117748399820563941439550147832509765625 : Int) * (54949703757333898195225 : Int) * (43116234934744665172461463620523684054456660132182713375229219623484708727231425340810902296826858095272718659099781982685952095679618378403390996561 : Int) = (27529107550277092308715130259162388451269275698927168611456424785814226452060845274574010578966470294760630345657700408909449375244140625 : Int) * 7281161958620126921637527959322044745769060479188195652284753469647706803178618429295146208826822519529706554691563509651449 * 5921614596650963898462489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F01LogP5 * (q11EdgeS005G003082F01LogY ^ 2)) = N3.frac (27529107550277092308715130259162388451269275698927168611456424785814226452060845274574010578966470294760630345657700408909449375244140625) (43116234934744665172461463620523684054456660132182713375229219623484708727231425340810902296826858095272718659099781982685952095679618378403390996561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43116234934744665172461463620523684054456660132182713375229219623484708727231425340810902296826858095272718659099781982685952095679618378403390996561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (43116234934744665172461463620523684054456660132182713375229219623484708727231425340810902296826858095272718659099781982685952095679618378403390996561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27529107550277092308715130259162388451269275698927168611456424785814226452060845274574010578966470294760630345657700408909449375244140625 : Int) * 43116234934744665172461463620523684054456660132182713375229219623484708727231425340810902296826858095272718659099781982685952095679618378403390996561 = (27529107550277092308715130259162388451269275698927168611456424785814226452060845274574010578966470294760630345657700408909449375244140625 : Int) * 43116234934744665172461463620523684054456660132182713375229219623484708727231425340810902296826858095272718659099781982685952095679618378403390996561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F01LogP5 * (q11EdgeS005G003082F01LogY ^ 2)) = q11EdgeS005G003082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F01LogY ^ 2) 5 q11EdgeS005G003082F01LogP5 q11EdgeS005G003082F01LogP6 q11EdgeS005G003082F01LogP5_exact hBridge19
def q11EdgeS005G003082F01LogPositive : QI := ⟨((78089421323 : Rat) / 34359738368), ((1249430741169 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082F01LogPositive_exact : logPos q11EdgeS005G003082F01LogArgument q11EdgeS005G003082F01LogK = q11EdgeS005G003082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082F01LogArgument q11EdgeS005G003082F01LogK q11EdgeS005G003082F01LogDown q11EdgeS005G003082F01LogUp q11EdgeS005G003082F01LogY q11EdgeS005G003082F01LogH0 q11EdgeS005G003082F01LogP6 q11EdgeS005G003082F01LogPositive
    q11EdgeS005G003082F01LogDown_exact q11EdgeS005G003082F01LogUp_exact q11EdgeS005G003082F01LogY_exact q11EdgeS005G003082F01LogH0_exact q11EdgeS005G003082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F01LogDown = N3.frac (1333925159291) (1099511627776) := by simp only [q11EdgeS005G003082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082F01LogUp = N3.frac (333481289823) (274877906944) := by simp only [q11EdgeS005G003082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082F01LogY = N3.frac (234413531515) (2433436787067) := by simp only [q11EdgeS005G003082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082F01LogH0 = N3.frac (187464458509037611259764756508179110218836499190551613378454022482535608991229490495245049905599132122911296482502457446228116) (186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191) := by simp only [q11EdgeS005G003082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082F01LogP6 = N3.frac (27529107550277092308715130259162388451269275698927168611456424785814226452060845274574010578966470294760630345657700408909449375244140625) (43116234934744665172461463620523684054456660132182713375229219623484708727231425340810902296826858095272718659099781982685952095679618378403390996561) := by simp only [q11EdgeS005G003082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1333925159291 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2433436787067 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2433436787067 ≤ (234413531515 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G003082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (234413531515 : Int) * (187464458509037611259764756508179110218836499190551613378454022482535608991229490495245049905599132122911296482502457446228116 : Int) * (454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797 : Int) = (43944205752650697999361184601216345208547888249636642612924327621188379515375291528804518463693909932850716051550598454636340887845075740 : Int) * 2433436787067 * 186883156937916590988696550955932481808072552299163688408642005720957807948251206351908752693221778001262468237083463414387191 := by decide +kernel
  have hBridge21 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogH0) = N3.frac (43944205752650697999361184601216345208547888249636642612924327621188379515375291528804518463693909932850716051550598454636340887845075740) (454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (43944205752650697999361184601216345208547888249636642612924327621188379515375291528804518463693909932850716051550598454636340887845075740 : Int) * (454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797 : Int) = (87888411505301395998722369202432690417095776499273285225848655242376759030750583057609036927387819865701432103101196909272681775690151480 : Int) * 1 * 454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogH0)) = N3.frac (87888411505301395998722369202432690417095776499273285225848655242376759030750583057609036927387819865701432103101196909272681775690151480) (454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (43116234934744665172461463620523684054456660132182713375229219623484708727231425340810902296826858095272718659099781982685952095679618378403390996561 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (104920632210031000423293317480599459045455234894458293561615959385230337063598374571497767557595600312552783874937993930507478290586485918538632407929155086276587 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (234413531515 : Int) * (27529107550277092308715130259162388451269275698927168611456424785814226452060845274574010578966470294760630345657700408909449375244140625 : Int) * (104920632210031000423293317480599459045455234894458293561615959385230337063598374571497767557595600312552783874937993930507478290586485918538632407929155086276587 : Int) = (6453195320316703624891558296163492662724282400801687490991359421578690297355511590468893657052500080569182360913096698206323597905089419217529296875 : Int) * 2433436787067 * 43116234934744665172461463620523684054456660132182713375229219623484708727231425340810902296826858095272718659099781982685952095679618378403390996561 := by decide +kernel
  have hBridge31 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogP6) = N3.frac (6453195320316703624891558296163492662724282400801687490991359421578690297355511590468893657052500080569182360913096698206323597905089419217529296875) (104920632210031000423293317480599459045455234894458293561615959385230337063598374571497767557595600312552783874937993930507478290586485918538632407929155086276587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2433436787067 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (234413531515 : Int) * (234413531515 : Int) * (5921614596650963898462489 : Int) = (54949703757333898195225 : Int) * 2433436787067 * 2433436787067 := by decide +kernel
  have hBridge36 : (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) = N3.frac (54949703757333898195225) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G003082F01LogY ^ 2) = (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogY) := pow_two q11EdgeS005G003082F01LogY
  have hBridge38 : (q11EdgeS005G003082F01LogY ^ 2) = N3.frac (54949703757333898195225) (5921614596650963898462489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5921614596650963898462489 - (54949703757333898195225 : Int) * 1) * (5921614596650963898462489 : Int) = (5866664892893630000267264 : Int) * 1 * 5921614596650963898462489 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G003082F01LogY ^ 2)) = N3.frac (5866664892893630000267264) (5921614596650963898462489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (104920632210031000423293317480599459045455234894458293561615959385230337063598374571497767557595600312552783874937993930507478290586485918538632407929155086276587 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5921614596650963898462489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (103947019766351526296494889856887285646278419801587184952054596679745726902666219172654701242359435362955346719081917137881110131328305239769889364543854358822912 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5866664892893630000267264 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (6453195320316703624891558296163492662724282400801687490991359421578690297355511590468893657052500080569182360913096698206323597905089419217529296875 : Int) * 5921614596650963898462489 * (103947019766351526296494889856887285646278419801587184952054596679745726902666219172654701242359435362955346719081917137881110131328305239769889364543854358822912 : Int) = (6453195320316703624891558296163492662724282400801687490991359421578690297355511590468893657052500080569182360913096698206323597905089419217529296875 : Int) * 104920632210031000423293317480599459045455234894458293561615959385230337063598374571497767557595600312552783874937993930507478290586485918538632407929155086276587 * (5866664892893630000267264 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogP6) / ((1 : Rat) - (q11EdgeS005G003082F01LogY ^ 2))) = N3.frac (6453195320316703624891558296163492662724282400801687490991359421578690297355511590468893657052500080569182360913096698206323597905089419217529296875) (103947019766351526296494889856887285646278419801587184952054596679745726902666219172654701242359435362955346719081917137881110131328305239769889364543854358822912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (103947019766351526296494889856887285646278419801587184952054596679745726902666219172654701242359435362955346719081917137881110131328305239769889364543854358822912 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (51973509883175763148247444928443642823139209900793592476027298339872863451333109586327350621179717681477673359540958568940555065664152619884944682271927179411456 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (6453195320316703624891558296163492662724282400801687490991359421578690297355511590468893657052500080569182360913096698206323597905089419217529296875 : Int) * (51973509883175763148247444928443642823139209900793592476027298339872863451333109586327350621179717681477673359540958568940555065664152619884944682271927179411456 : Int) = (6453195320316703624891558296163492662724282400801687490991359421578690297355511590468893657052500080569182360913096698206323597905089419217529296875 : Int) * 1 * 103947019766351526296494889856887285646278419801587184952054596679745726902666219172654701242359435362955346719081917137881110131328305239769889364543854358822912 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogP6) / ((1 : Rat) - (q11EdgeS005G003082F01LogY ^ 2)))) = N3.frac (6453195320316703624891558296163492662724282400801687490991359421578690297355511590468893657052500080569182360913096698206323597905089419217529296875) (51973509883175763148247444928443642823139209900793592476027298339872863451333109586327350621179717681477673359540958568940555065664152619884944682271927179411456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G003082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G003082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G003082F01LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G003082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((333481289823 : Int) * 1099511627776 - (1333925159291 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G003082F01LogUp - q11EdgeS005G003082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1333925159291 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1333925159291 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1333925159291 : Int) = (1 : Int) * 1099511627776 * (1333925159291 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G003082F01LogUp - q11EdgeS005G003082F01LogDown) / q11EdgeS005G003082F01LogDown) = N3.frac (1) (1333925159291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (51973509883175763148247444928443642823139209900793592476027298339872863451333109586327350621179717681477673359540958568940555065664152619884944682271927179411456 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((87888411505301395998722369202432690417095776499273285225848655242376759030750583057609036927387819865701432103101196909272681775690151480 : Int) * 51973509883175763148247444928443642823139209900793592476027298339872863451333109586327350621179717681477673359540958568940555065664152619884944682271927179411456 - (6453195320316703624891558296163492662724282400801687490991359421578690297355511590468893657052500080569182360913096698206323597905089419217529296875 : Int) * 454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797) * (4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112 : Int) = (773417787405013543432234156581680923441675044579540503164141572217004253218480569147033389708338940549798676171796670892744843911887436578732834488475929211866705 : Int) * 454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797 * 51973509883175763148247444928443642823139209900793592476027298339872863451333109586327350621179717681477673359540958568940555065664152619884944682271927179411456 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogP6) / ((1 : Rat) - (q11EdgeS005G003082F01LogY ^ 2))))) = N3.frac (773417787405013543432234156581680923441675044579540503164141572217004253218480569147033389708338940549798676171796670892744843911887436578732834488475929211866705) (4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G003082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1908283358099238282401587133164482353869304257565072355582285867772202723385166853974917410769862299668207573263480095771991128948278308740206117885083385856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((773417787405013543432234156581680923441675044579540503164141572217004253218480569147033389708338940549798676171796670892744843911887436578732834488475929211866705 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112) * (1908283358099238282401587133164482353869304257565072355582285867772202723385166853974917410769862299668207573263480095771991128948278308740206117885083385856000000000000000000000 : Int) = (4336958027977809814071060102550449548080225010646544530250724270586838246844994199844527080463189750398655451402366574657616871091538329312408543417096202197640413274136578670981 : Int) * 4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogP6) / ((1 : Rat) - (q11EdgeS005G003082F01LogY ^ 2))))) + ((q11EdgeS005G003082F01LogK : Rat) * L2.lo)) = N3.frac (4336958027977809814071060102550449548080225010646544530250724270586838246844994199844527080463189750398655451402366574657616871091538329312408543417096202197640413274136578670981) (1908283358099238282401587133164482353869304257565072355582285867772202723385166853974917410769862299668207573263480095771991128948278308740206117885083385856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (51973509883175763148247444928443642823139209900793592476027298339872863451333109586327350621179717681477673359540958568940555065664152619884944682271927179411456 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((87888411505301395998722369202432690417095776499273285225848655242376759030750583057609036927387819865701432103101196909272681775690151480 : Int) * 51973509883175763148247444928443642823139209900793592476027298339872863451333109586327350621179717681477673359540958568940555065664152619884944682271927179411456 + (6453195320316703624891558296163492662724282400801687490991359421578690297355511590468893657052500080569182360913096698206323597905089419217529296875 : Int) * 454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797) * (4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112 : Int) = (773417787406007335511562928939914223419284222449600042653865032090616922569403687452826138493271150172984761184204324976325460803411210412810218259035428723585455 : Int) * 454768348975941679164367299872428786034019498610907209712238912558222201119459650986395657296549086568265281776622522833823007689759258797 * 51973509883175763148247444928443642823139209900793592476027298339872863451333109586327350621179717681477673359540958568940555065664152619884944682271927179411456 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogP6) / ((1 : Rat) - (q11EdgeS005G003082F01LogY ^ 2))))) = N3.frac (773417787406007335511562928939914223419284222449600042653865032090616922569403687452826138493271150172984761184204324976325460803411210412810218259035428723585455) (4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1333925159291 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((773417787406007335511562928939914223419284222449600042653865032090616922569403687452826138493271150172984761184204324976325460803411210412810218259035428723585455 : Int) * 1333925159291 + (1 : Int) * 4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112) * (4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112 : Int) = (773417787409007474037424178889836960819323502999649469019243843832729710589181481577179490874984778572096598010525280762590270039238333194014502466108169028858287 : Int) * 4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112 * 1333925159291 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogP6) / ((1 : Rat) - (q11EdgeS005G003082F01LogY ^ 2))))) + ((q11EdgeS005G003082F01LogUp - q11EdgeS005G003082F01LogDown) / q11EdgeS005G003082F01LogDown)) = N3.frac (773417787409007474037424178889836960819323502999649469019243843832729710589181481577179490874984778572096598010525280762590270039238333194014502466108169028858287) (4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G003082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1908283358099238282401587133164482353869304257565072355582285867772202723385166853974917410769862299668207573263480095771991128948278308740206117885083385856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((773417787409007474037424178889836960819323502999649469019243843832729710589181481577179490874984778572096598010525280762590270039238333194014502466108169028858287 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112) * (1908283358099238282401587133164482353869304257565072355582285867772202723385166853974917410769862299668207573263480095771991128948278308740206117885083385856000000000000000000000 : Int) = (4336958027979714268596624250066304211292473630774498749757582824045437708034580466527465051875802563555136021161840911593741085585006069392625397606873890735326286411422199922299 : Int) * 4001960261004533762415053259490160497381719162361106620654101972170210485752649438147205997830838261473780848684653809808422740056139751731140740534938392814682112 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogP6) / ((1 : Rat) - (q11EdgeS005G003082F01LogY ^ 2))))) + ((q11EdgeS005G003082F01LogUp - q11EdgeS005G003082F01LogDown) / q11EdgeS005G003082F01LogDown)) + ((q11EdgeS005G003082F01LogK : Rat) * L2.hi)) = N3.frac (4336958027979714268596624250066304211292473630774498749757582824045437708034580466527465051875802563555136021161840911593741085585006069392625397606873890735326286411422199922299) (1908283358099238282401587133164482353869304257565072355582285867772202723385166853974917410769862299668207573263480095771991128948278308740206117885083385856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1908283358099238282401587133164482353869304257565072355582285867772202723385166853974917410769862299668207573263480095771991128948278308740206117885083385856000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2498861482336 : Int) * 1908283358099238282401587133164482353869304257565072355582285867772202723385166853974917410769862299668207573263480095771991128948278308740206117885083385856000000000000000000000 ≤ (4336958027977809814071060102550449548080225010646544530250724270586838246844994199844527080463189750398655451402366574657616871091538329312408543417096202197640413274136578670981 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (4336958027977809814071060102550449548080225010646544530250724270586838246844994199844527080463189750398655451402366574657616871091538329312408543417096202197640413274136578670981 : Int) * 1099511627776 < ((2498861482336 : Int)+1) * 1908283358099238282401587133164482353869304257565072355582285867772202723385166853974917410769862299668207573263480095771991128948278308740206117885083385856000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogP6) / ((1 : Rat) - (q11EdgeS005G003082F01LogY ^ 2))))) + ((q11EdgeS005G003082F01LogK : Rat) * L2.lo))) = N3.frac (2498861482336) 1099511627776 := root129_rdn_cert (2498861482336 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1908283358099238282401587133164482353869304257565072355582285867772202723385166853974917410769862299668207573263480095771991128948278308740206117885083385856000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2498861482338 : Int)-1) * 1908283358099238282401587133164482353869304257565072355582285867772202723385166853974917410769862299668207573263480095771991128948278308740206117885083385856000000000000000000000 < (4336958027979714268596624250066304211292473630774498749757582824045437708034580466527465051875802563555136021161840911593741085585006069392625397606873890735326286411422199922299 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (4336958027979714268596624250066304211292473630774498749757582824045437708034580466527465051875802563555136021161840911593741085585006069392625397606873890735326286411422199922299 : Int) * 1099511627776 ≤ (2498861482338 : Int) * 1908283358099238282401587133164482353869304257565072355582285867772202723385166853974917410769862299668207573263480095771991128948278308740206117885083385856000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogP6) / ((1 : Rat) - (q11EdgeS005G003082F01LogY ^ 2))))) + ((q11EdgeS005G003082F01LogUp - q11EdgeS005G003082F01LogDown) / q11EdgeS005G003082F01LogDown)) + ((q11EdgeS005G003082F01LogK : Rat) * L2.hi))) = N3.frac (2498861482338) 1099511627776 := root129_rup_cert (2498861482338 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G003082F01LogPositive.lo = N3.frac (78089421323) (34359738368) := by simp only [q11EdgeS005G003082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G003082F01LogPositive.hi = N3.frac (1249430741169) (549755813888) := by simp only [q11EdgeS005G003082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2498861482336 : Int) * 34359738368 = (78089421323 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogP6) / ((1 : Rat) - (q11EdgeS005G003082F01LogY ^ 2))))) + ((q11EdgeS005G003082F01LogK : Rat) * L2.lo))) = q11EdgeS005G003082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2498861482338 : Int) * 549755813888 = (1249430741169 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F01LogY * q11EdgeS005G003082F01LogP6) / ((1 : Rat) - (q11EdgeS005G003082F01LogY ^ 2))))) + ((q11EdgeS005G003082F01LogUp - q11EdgeS005G003082F01LogDown) / q11EdgeS005G003082F01LogDown)) + ((q11EdgeS005G003082F01LogK : Rat) * L2.hi))) = q11EdgeS005G003082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G003082F01LogValue : QI := ⟨((78089421323 : Rat) / 34359738368), ((1249430741169 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082F01LogValue_exact : logI q11EdgeS005G003082F01LogArgument = q11EdgeS005G003082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082F01LogArgument q11EdgeS005G003082F01LogK q11EdgeS005G003082F01LogPositive q11EdgeS005G003082F01LogValue q11EdgeS005G003082F01LogK_exact q11EdgeS005G003082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F01LogArgument = N3.frac (653043449887843045903870017983427287826932201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 67285340335009982600929153190114580025000000 < (653043449887843045903870017983427287826932201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082F01LogPositive.lo = N3.frac (78089421323) (34359738368) := by simp only [q11EdgeS005G003082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082F01LogPositive.hi = N3.frac (1249430741169) (549755813888) := by simp only [q11EdgeS005G003082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082F01LogValue.lo = N3.frac (78089421323) (34359738368) := by simp only [q11EdgeS005G003082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082F01LogValue.hi = N3.frac (1249430741169) (549755813888) := by simp only [q11EdgeS005G003082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (78089421323 : Int) * 34359738368 = (78089421323 : Int) * 34359738368 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082F01LogPositive.lo = q11EdgeS005G003082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1249430741169 : Int) * 549755813888 = (1249430741169 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082F01LogPositive.hi = q11EdgeS005G003082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082F01AtanMagnitude : Rat := ((23855091101873593295149 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082F01AtanReduced : Rat := ((9163955391050000000000 : Rat) / 23855091101873593295149)
def q11EdgeS005G003082F01AtanRatio : Rat := ((-5527180319773593295149 : Rat) / 56874137594797186590298)
def q11EdgeS005G003082F01AtanDown : Rat := ((-53426735661 : Rat) / 549755813888)
def q11EdgeS005G003082F01AtanUp : Rat := ((-106853471321 : Rat) / 1099511627776)
def q11EdgeS005G003082F01AtanIndex : Nat := 2
theorem q11EdgeS005G003082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082F01AtanArgument = q11EdgeS005G003082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082F01AtanArgument = N3.frac (23855091101873593295149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9163955391050000000000 ≤ (23855091101873593295149 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082F01AtanMagnitude = N3.frac (23855091101873593295149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23855091101873593295149 : Int) * 9163955391050000000000 = (23855091101873593295149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082F01AtanArgument = q11EdgeS005G003082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082F01AtanMagnitude = q11EdgeS005G003082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G003082F01AtanMagnitude = N3.frac (23855091101873593295149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9163955391050000000000 < (23855091101873593295149 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G003082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23855091101873593295149 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23855091101873593295149 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9163955391050000000000 * (23855091101873593295149 : Int) = (9163955391050000000000 : Int) * 1 * (23855091101873593295149 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G003082F01AtanMagnitude) = N3.frac (9163955391050000000000) (23855091101873593295149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G003082F01AtanReduced = N3.frac (9163955391050000000000) (23855091101873593295149) := by simp only [q11EdgeS005G003082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (23855091101873593295149 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (23855091101873593295149 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9163955391050000000000 : Int) * 23855091101873593295149 = (9163955391050000000000 : Int) * 23855091101873593295149 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G003082F01AtanMagnitude) = q11EdgeS005G003082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G003082F01AtanIndex_exact : atIdx q11EdgeS005G003082F01AtanReduced = q11EdgeS005G003082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G003082F01AtanReduced = N3.frac (9163955391050000000000) (23855091101873593295149) := by simp only [q11EdgeS005G003082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (23855091101873593295149 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 23855091101873593295149 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (23855091101873593295149 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 23855091101873593295149 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (23855091101873593295149 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (9163955391050000000000 : Int) * 8 < (5 : Int) * 23855091101873593295149 := by decide +kernel
  have hBridge37 : q11EdgeS005G003082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G003082F01AtanIndex]
theorem q11EdgeS005G003082F01AtanRatio_exact : (q11EdgeS005G003082F01AtanReduced - (q11EdgeS005G003082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082F01AtanReduced * ((q11EdgeS005G003082F01AtanIndex : Rat) / 4)) = q11EdgeS005G003082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G003082F01AtanReduced = N3.frac (9163955391050000000000) (23855091101873593295149) := by simp only [q11EdgeS005G003082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G003082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G003082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G003082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23855091101873593295149 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (47710182203747186590298 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9163955391050000000000 : Int) * 2 - (1 : Int) * 23855091101873593295149) * (47710182203747186590298 : Int) = (-5527180319773593295149 : Int) * 23855091101873593295149 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082F01AtanReduced - ((q11EdgeS005G003082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5527180319773593295149) (47710182203747186590298) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23855091101873593295149 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23855091101873593295149 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9163955391050000000000 : Int) * (1 : Int) * (23855091101873593295149 : Int) = (4581977695525000000000 : Int) * 23855091101873593295149 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082F01AtanReduced * ((q11EdgeS005G003082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4581977695525000000000) (23855091101873593295149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (23855091101873593295149 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23855091101873593295149 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 23855091101873593295149 + (4581977695525000000000 : Int) * 1) * (23855091101873593295149 : Int) = (28437068797398593295149 : Int) * 1 * 23855091101873593295149 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082F01AtanReduced * ((q11EdgeS005G003082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28437068797398593295149) (23855091101873593295149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47710182203747186590298 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (23855091101873593295149 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56874137594797186590298 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28437068797398593295149 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-5527180319773593295149 : Int) * 23855091101873593295149 * (56874137594797186590298 : Int) = (-5527180319773593295149 : Int) * 47710182203747186590298 * (28437068797398593295149 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082F01AtanReduced - ((q11EdgeS005G003082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082F01AtanReduced * ((q11EdgeS005G003082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5527180319773593295149) (56874137594797186590298) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082F01AtanRatio = N3.frac (-5527180319773593295149) (56874137594797186590298) := by simp only [q11EdgeS005G003082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (56874137594797186590298 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (56874137594797186590298 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-5527180319773593295149 : Int) * 56874137594797186590298 = (-5527180319773593295149 : Int) * 56874137594797186590298 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082F01AtanReduced - ((q11EdgeS005G003082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082F01AtanReduced * ((q11EdgeS005G003082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082F01AtanDown_exact : rdn q11EdgeS005G003082F01AtanRatio = q11EdgeS005G003082F01AtanDown := by
  have hBridge1 : q11EdgeS005G003082F01AtanRatio = N3.frac (-5527180319773593295149) (56874137594797186590298) := by simp only [q11EdgeS005G003082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (56874137594797186590298 : Nat) := by decide +kernel
  have hInt3 : (-106853471322 : Int) * 56874137594797186590298 ≤ (-5527180319773593295149 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5527180319773593295149 : Int) * 1099511627776 < ((-106853471322 : Int)+1) * 56874137594797186590298 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082F01AtanRatio) = N3.frac (-106853471322) 1099511627776 := root129_rdn_cert (-106853471322 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-106853471322 : Int) * 549755813888 = (-53426735661 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082F01AtanRatio) = q11EdgeS005G003082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082F01AtanUp_exact : rup q11EdgeS005G003082F01AtanRatio = q11EdgeS005G003082F01AtanUp := by
  have hBridge1 : q11EdgeS005G003082F01AtanRatio = N3.frac (-5527180319773593295149) (56874137594797186590298) := by simp only [q11EdgeS005G003082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (56874137594797186590298 : Nat) := by decide +kernel
  have hInt3 : ((-106853471321 : Int)-1) * 56874137594797186590298 < (-5527180319773593295149 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5527180319773593295149 : Int) * 1099511627776 ≤ (-106853471321 : Int) * 56874137594797186590298 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082F01AtanRatio) = N3.frac (-106853471321) 1099511627776 := root129_rup_cert (-106853471321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082F01AtanUp = N3.frac (-106853471321) (1099511627776) := by simp only [q11EdgeS005G003082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-106853471321 : Int) * 1099511627776 = (-106853471321 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082F01AtanRatio) = q11EdgeS005G003082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082F01AtanH0 : Rat := ((967826199874739992375431307922298396776033232819993045586713393513535302390530758650939477037845631802997118916869139653 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G003082F01AtanH1 : Rat := ((3194242936870739486657305833256643568906863086029805931231711942493274567559428489927378912316041 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G003082F01AtanH2 : Rat := ((2111502065741279716295478094497977439397346280887185472867886526551217013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G003082F01AtanH3 : Rat := ((997458580271532554882278339355863129746443925111 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G003082F01AtanH4 : Rat := ((3298856259189716908479695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G003082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082F01AtanP1 : Rat := ((2854416083390369106921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G003082F01AtanP2 : Rat := ((8147691177117614603355686060524299130100241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G003082F01AtanP3 : Rat := ((23256900738462327634693650504349297666415156717012691268376867961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G003082F01AtanP4 : Rat := ((66384871517680220261108789011153955391581928844278579774807099830504789438190708258081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G003082F01AtanP5 : Rat := ((189490044953869642571713544211087124054304008779118891045951502846001145836784337198626981229510539551278601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G003082F01AtanP6 : Rat := ((540883431958689560461222856478831931765143258154091149784023446812533934651616962198704199681962931963155501762729358556028297521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G003082F01AtanH6_exact : hsum (-q11EdgeS005G003082F01AtanDown ^ 2) 6 0 = q11EdgeS005G003082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge8 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (-2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082F01AtanH5_exact : hsum (-q11EdgeS005G003082F01AtanDown ^ 2) 5 1 = q11EdgeS005G003082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge8 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (-2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2854416083390369106921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH6)) = q11EdgeS005G003082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F01AtanDown ^ 2) 5 0 q11EdgeS005G003082F01AtanH6 q11EdgeS005G003082F01AtanH5 q11EdgeS005G003082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4330e0d7755068dd : q11EdgeS005G003082F01AtanH4 = N3.frac (3298856259189716908479695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanH4_exact : hsum (-q11EdgeS005G003082F01AtanDown ^ 2) 4 2 = q11EdgeS005G003082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge8 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (-2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F01AtanH4 = N3.frac (3298856259189716908479695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4330e0d7755068dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2854416083390369106921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2854416083390369106921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH5) = N3.frac (-2854416083390369106921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2854416083390369106921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3298856259189716908479695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH5)) = N3.frac (3298856259189716908479695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3298856259189716908479695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3298856259189716908479695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH5)) = q11EdgeS005G003082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F01AtanDown ^ 2) 4 1 q11EdgeS005G003082F01AtanH5 q11EdgeS005G003082F01AtanH4 q11EdgeS005G003082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_777169ac7fc896d7 : q11EdgeS005G003082F01AtanH3 = N3.frac (997458580271532554882278339355863129746443925111) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanH3_exact : hsum (-q11EdgeS005G003082F01AtanDown ^ 2) 3 3 = q11EdgeS005G003082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge8 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (-2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F01AtanH3 = N3.frac (997458580271532554882278339355863129746443925111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_777169ac7fc896d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F01AtanH4 = N3.frac (3298856259189716908479695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4330e0d7755068dd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2854416083390369106921 : Int) * (3298856259189716908479695 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1046256484780457340393569019511635181001385455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH4) = N3.frac (-1046256484780457340393569019511635181001385455) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1046256484780457340393569019511635181001385455 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (997458580271532554882278339355863129746443925111 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH4)) = N3.frac (997458580271532554882278339355863129746443925111) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (997458580271532554882278339355863129746443925111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (997458580271532554882278339355863129746443925111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH4)) = q11EdgeS005G003082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F01AtanDown ^ 2) 3 2 q11EdgeS005G003082F01AtanH4 q11EdgeS005G003082F01AtanH3 q11EdgeS005G003082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7780556e1135b4d8 : q11EdgeS005G003082F01AtanH2 = N3.frac (2111502065741279716295478094497977439397346280887185472867886526551217013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanH2_exact : hsum (-q11EdgeS005G003082F01AtanDown ^ 2) 2 4 = q11EdgeS005G003082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge8 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (-2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F01AtanH2 = N3.frac (2111502065741279716295478094497977439397346280887185472867886526551217013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7780556e1135b4d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F01AtanH3 = N3.frac (997458580271532554882278339355863129746443925111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_777169ac7fc896d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2854416083390369106921 : Int) * (997458580271532554882278339355863129746443925111 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2847161814042786046885342216669279991519056508258717224434186875793231 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH3) = N3.frac (-2847161814042786046885342216669279991519056508258717224434186875793231) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2847161814042786046885342216669279991519056508258717224434186875793231 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2111502065741279716295478094497977439397346280887185472867886526551217013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH3)) = N3.frac (2111502065741279716295478094497977439397346280887185472867886526551217013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2111502065741279716295478094497977439397346280887185472867886526551217013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2111502065741279716295478094497977439397346280887185472867886526551217013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH3)) = q11EdgeS005G003082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F01AtanDown ^ 2) 2 3 q11EdgeS005G003082F01AtanH3 q11EdgeS005G003082F01AtanH2 q11EdgeS005G003082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dc48955cdf9ee929 : q11EdgeS005G003082F01AtanH1 = N3.frac (3194242936870739486657305833256643568906863086029805931231711942493274567559428489927378912316041) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanH1_exact : hsum (-q11EdgeS005G003082F01AtanDown ^ 2) 1 5 = q11EdgeS005G003082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge8 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (-2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F01AtanH1 = N3.frac (3194242936870739486657305833256643568906863086029805931231711942493274567559428489927378912316041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc48955cdf9ee929
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F01AtanH2 = N3.frac (2111502065741279716295478094497977439397346280887185472867886526551217013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7780556e1135b4d8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2854416083390369106921 : Int) * (2111502065741279716295478094497977439397346280887185472867886526551217013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-6027105456563897314860759845803138648286837348542966190485366840203522305120987418530471246973 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH2) = N3.frac (-6027105456563897314860759845803138648286837348542966190485366840203522305120987418530471246973) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-6027105456563897314860759845803138648286837348542966190485366840203522305120987418530471246973 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3194242936870739486657305833256643568906863086029805931231711942493274567559428489927378912316041 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH2)) = N3.frac (3194242936870739486657305833256643568906863086029805931231711942493274567559428489927378912316041) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3194242936870739486657305833256643568906863086029805931231711942493274567559428489927378912316041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3194242936870739486657305833256643568906863086029805931231711942493274567559428489927378912316041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH2)) = q11EdgeS005G003082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F01AtanDown ^ 2) 1 4 q11EdgeS005G003082F01AtanH2 q11EdgeS005G003082F01AtanH1 q11EdgeS005G003082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_81c71323b2dd71a0 : q11EdgeS005G003082F01AtanH0 = N3.frac (967826199874739992375431307922298396776033232819993045586713393513535302390530758650939477037845631802997118916869139653) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanH0_exact : hsum (-q11EdgeS005G003082F01AtanDown ^ 2) 0 6 = q11EdgeS005G003082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge8 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (-2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F01AtanH0 = N3.frac (967826199874739992375431307922298396776033232819993045586713393513535302390530758650939477037845631802997118916869139653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_81c71323b2dd71a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F01AtanH1 = N3.frac (3194242936870739486657305833256643568906863086029805931231711942493274567559428489927378912316041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc48955cdf9ee929
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2854416083390369106921 : Int) * (3194242936870739486657305833256643568906863086029805931231711942493274567559428489927378912316041 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3039232804419975415124240145240247381131542804275560311532555967079282059160510814308043482518689586478194764290806587 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH1) = N3.frac (-3039232804419975415124240145240247381131542804275560311532555967079282059160510814308043482518689586478194764290806587) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3039232804419975415124240145240247381131542804275560311532555967079282059160510814308043482518689586478194764290806587 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967826199874739992375431307922298396776033232819993045586713393513535302390530758650939477037845631802997118916869139653 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH1)) = N3.frac (967826199874739992375431307922298396776033232819993045586713393513535302390530758650939477037845631802997118916869139653) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967826199874739992375431307922298396776033232819993045586713393513535302390530758650939477037845631802997118916869139653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967826199874739992375431307922298396776033232819993045586713393513535302390530758650939477037845631802997118916869139653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082F01AtanDown ^ 2)) * q11EdgeS005G003082F01AtanH1)) = q11EdgeS005G003082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F01AtanDown ^ 2) 0 5 q11EdgeS005G003082F01AtanH1 q11EdgeS005G003082F01AtanH0 q11EdgeS005G003082F01AtanH1_exact hBridge33
theorem q11EdgeS005G003082F01AtanP0_exact : (q11EdgeS005G003082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G003082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9a28e4c8fcf8e4e0 : q11EdgeS005G003082F01AtanP1 = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanP1_exact : (q11EdgeS005G003082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G003082F01AtanP1 = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9a28e4c8fcf8e4e0
  have hBridge2 : q11EdgeS005G003082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge10 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2854416083390369106921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F01AtanP0 * (q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2854416083390369106921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2854416083390369106921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F01AtanP0 * (q11EdgeS005G003082F01AtanDown ^ 2)) = q11EdgeS005G003082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F01AtanDown ^ 2) 0 q11EdgeS005G003082F01AtanP0 q11EdgeS005G003082F01AtanP1 q11EdgeS005G003082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5e740f4b37694a80 : q11EdgeS005G003082F01AtanP2 = N3.frac (8147691177117614603355686060524299130100241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanP2_exact : (q11EdgeS005G003082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G003082F01AtanP2 = N3.frac (8147691177117614603355686060524299130100241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e740f4b37694a80
  have hBridge2 : q11EdgeS005G003082F01AtanP1 = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9a28e4c8fcf8e4e0
  have hBridge3 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge10 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2854416083390369106921 : Int) * (2854416083390369106921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8147691177117614603355686060524299130100241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F01AtanP1 * (q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (8147691177117614603355686060524299130100241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8147691177117614603355686060524299130100241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8147691177117614603355686060524299130100241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F01AtanP1 * (q11EdgeS005G003082F01AtanDown ^ 2)) = q11EdgeS005G003082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F01AtanDown ^ 2) 1 q11EdgeS005G003082F01AtanP1 q11EdgeS005G003082F01AtanP2 q11EdgeS005G003082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_14d48a14d4f306bc : q11EdgeS005G003082F01AtanP3 = N3.frac (23256900738462327634693650504349297666415156717012691268376867961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanP3_exact : (q11EdgeS005G003082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G003082F01AtanP3 = N3.frac (23256900738462327634693650504349297666415156717012691268376867961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_14d48a14d4f306bc
  have hBridge2 : q11EdgeS005G003082F01AtanP2 = N3.frac (8147691177117614603355686060524299130100241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e740f4b37694a80
  have hBridge3 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge10 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8147691177117614603355686060524299130100241 : Int) * (2854416083390369106921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (23256900738462327634693650504349297666415156717012691268376867961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F01AtanP2 * (q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (23256900738462327634693650504349297666415156717012691268376867961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23256900738462327634693650504349297666415156717012691268376867961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (23256900738462327634693650504349297666415156717012691268376867961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F01AtanP2 * (q11EdgeS005G003082F01AtanDown ^ 2)) = q11EdgeS005G003082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F01AtanDown ^ 2) 2 q11EdgeS005G003082F01AtanP2 q11EdgeS005G003082F01AtanP3 q11EdgeS005G003082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_26e4f90b2821f073 : q11EdgeS005G003082F01AtanP4 = N3.frac (66384871517680220261108789011153955391581928844278579774807099830504789438190708258081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanP4_exact : (q11EdgeS005G003082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G003082F01AtanP4 = N3.frac (66384871517680220261108789011153955391581928844278579774807099830504789438190708258081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_26e4f90b2821f073
  have hBridge2 : q11EdgeS005G003082F01AtanP3 = N3.frac (23256900738462327634693650504349297666415156717012691268376867961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_14d48a14d4f306bc
  have hBridge3 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge10 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23256900738462327634693650504349297666415156717012691268376867961 : Int) * (2854416083390369106921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (66384871517680220261108789011153955391581928844278579774807099830504789438190708258081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F01AtanP3 * (q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (66384871517680220261108789011153955391581928844278579774807099830504789438190708258081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66384871517680220261108789011153955391581928844278579774807099830504789438190708258081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (66384871517680220261108789011153955391581928844278579774807099830504789438190708258081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F01AtanP3 * (q11EdgeS005G003082F01AtanDown ^ 2)) = q11EdgeS005G003082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F01AtanDown ^ 2) 3 q11EdgeS005G003082F01AtanP3 q11EdgeS005G003082F01AtanP4 q11EdgeS005G003082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_beb143ed02e034e4 : q11EdgeS005G003082F01AtanP5 = N3.frac (189490044953869642571713544211087124054304008779118891045951502846001145836784337198626981229510539551278601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanP5_exact : (q11EdgeS005G003082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G003082F01AtanP5 = N3.frac (189490044953869642571713544211087124054304008779118891045951502846001145836784337198626981229510539551278601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_beb143ed02e034e4
  have hBridge2 : q11EdgeS005G003082F01AtanP4 = N3.frac (66384871517680220261108789011153955391581928844278579774807099830504789438190708258081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_26e4f90b2821f073
  have hBridge3 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge10 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66384871517680220261108789011153955391581928844278579774807099830504789438190708258081 : Int) * (2854416083390369106921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (189490044953869642571713544211087124054304008779118891045951502846001145836784337198626981229510539551278601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F01AtanP4 * (q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (189490044953869642571713544211087124054304008779118891045951502846001145836784337198626981229510539551278601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189490044953869642571713544211087124054304008779118891045951502846001145836784337198626981229510539551278601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (189490044953869642571713544211087124054304008779118891045951502846001145836784337198626981229510539551278601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F01AtanP4 * (q11EdgeS005G003082F01AtanDown ^ 2)) = q11EdgeS005G003082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F01AtanDown ^ 2) 4 q11EdgeS005G003082F01AtanP4 q11EdgeS005G003082F01AtanP5 q11EdgeS005G003082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bf9b830be2f15c45 : q11EdgeS005G003082F01AtanP6 = N3.frac (540883431958689560461222856478831931765143258154091149784023446812533934651616962198704199681962931963155501762729358556028297521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanP6_exact : (q11EdgeS005G003082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G003082F01AtanP6 = N3.frac (540883431958689560461222856478831931765143258154091149784023446812533934651616962198704199681962931963155501762729358556028297521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bf9b830be2f15c45
  have hBridge2 : q11EdgeS005G003082F01AtanP5 = N3.frac (189490044953869642571713544211087124054304008779118891045951502846001145836784337198626981229510539551278601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_beb143ed02e034e4
  have hBridge3 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53426735661 : Int) * (-53426735661 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2854416083390369106921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F01AtanDown ^ 2) = (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanDown) := pow_two q11EdgeS005G003082F01AtanDown
  have hBridge10 : (q11EdgeS005G003082F01AtanDown ^ 2) = N3.frac (2854416083390369106921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189490044953869642571713544211087124054304008779118891045951502846001145836784337198626981229510539551278601 : Int) * (2854416083390369106921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (540883431958689560461222856478831931765143258154091149784023446812533934651616962198704199681962931963155501762729358556028297521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F01AtanP5 * (q11EdgeS005G003082F01AtanDown ^ 2)) = N3.frac (540883431958689560461222856478831931765143258154091149784023446812533934651616962198704199681962931963155501762729358556028297521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (540883431958689560461222856478831931765143258154091149784023446812533934651616962198704199681962931963155501762729358556028297521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (540883431958689560461222856478831931765143258154091149784023446812533934651616962198704199681962931963155501762729358556028297521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F01AtanP5 * (q11EdgeS005G003082F01AtanDown ^ 2)) = q11EdgeS005G003082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F01AtanDown ^ 2) 5 q11EdgeS005G003082F01AtanP5 q11EdgeS005G003082F01AtanP6 q11EdgeS005G003082F01AtanP5_exact hBridge19
def q11EdgeS005G003082F01AtanSeries : QI := ⟨((-15627721975648307852819454779348854724820967946924030445119321577156525565988875723152079734762940768686972677338054865685250864285456190377576748707382097 : Rat) / (385 * 2 ^ 507)), ((-15627721975499883187484627843149993418200645787217484169148639784832489710418343242765960468424336364287081268036645799664640201681818580325894404672945327 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS005G003082F01AtanShifted : QI := ⟨((5642368378976965894359363765677943520371477984529142178313502777749922698676854905920385641222671805087068308585207627893732666561735148112407229697221957710734604445567 : Rat) / (36716461181640625 * 2 ^ 507)), ((1128473675798224154699969898699782108805561087398958363530435806258622503762704604669754785177850148646818472802765967543563701708294367161220012727870180462924585642829 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS005G003082F01AtanPositive : QI := ⟨((3704545191568833331021553002080090365680581910967579463218984584423263754705991486703234904095797552568183201959740103505579347057174569680873956785562758936674130580659 : Rat) / (7343292236328125 * 2 ^ 507)), ((18522725957858321534325170622501204900640479563045650573207244633894773482823795178429731964790085725867704407606807169521360712848440995286206455990680402637205966608513 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS005G003082F01AtanValue : QI := ⟨((661920931091 : Rat) / 549755813888), ((165480232773 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_833e1ca667df5676 : q11EdgeS005G003082F01AtanSeries.lo = N3.frac (-15627721975648307852819454779348854724820967946924030445119321577156525565988875723152079734762940768686972677338054865685250864285456190377576748707382097) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a99fff8781234504 : q11EdgeS005G003082F01AtanSeries.hi = N3.frac (-15627721975499883187484627843149993418200645787217484169148639784832489710418343242765960468424336364287081268036645799664640201681818580325894404672945327) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanSeries_exact : atser q11EdgeS005G003082F01AtanRatio = q11EdgeS005G003082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082F01AtanRatio q11EdgeS005G003082F01AtanDown q11EdgeS005G003082F01AtanUp q11EdgeS005G003082F01AtanH0 q11EdgeS005G003082F01AtanP6 q11EdgeS005G003082F01AtanSeries
    q11EdgeS005G003082F01AtanDown_exact q11EdgeS005G003082F01AtanUp_exact q11EdgeS005G003082F01AtanH0_exact q11EdgeS005G003082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F01AtanDown = N3.frac (-53426735661) (549755813888) := by simp only [q11EdgeS005G003082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082F01AtanUp = N3.frac (-106853471321) (1099511627776) := by simp only [q11EdgeS005G003082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082F01AtanH0 = N3.frac (967826199874739992375431307922298396776033232819993045586713393513535302390530758650939477037845631802997118916869139653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_81c71323b2dd71a0
  have hBridge7 : q11EdgeS005G003082F01AtanP6 = N3.frac (540883431958689560461222856478831931765143258154091149784023446812533934651616962198704199681962931963155501762729358556028297521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bf9b830be2f15c45
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-53426735661 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-53426735661 : Int) * (967826199874739992375431307922298396776033232819993045586713393513535302390530758650939477037845631802997118916869139653 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-51707794546497884883747323959228131572117222150025038042419659129015922626410588231933532409010557863262261899916150157969324265633 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanH0) = N3.frac (-51707794546497884883747323959228131572117222150025038042419659129015922626410588231933532409010557863262261899916150157969324265633) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G003082F01AtanDown) = N3.frac (53426735661) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-53426735661) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (53426735661 : Int) * (540883431958689560461222856478831931765143258154091149784023446812533934651616962198704199681962931963155501762729358556028297521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (28897636142671386618722030793905894860462297987194910665210577933879343548224187565613998633138793835596036784115160981457012509690328596381 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G003082F01AtanDown) * q11EdgeS005G003082F01AtanP6) = N3.frac (28897636142671386618722030793905894860462297987194910665210577933879343548224187565613998633138793835596036784115160981457012509690328596381) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (28897636142671386618722030793905894860462297987194910665210577933879343548224187565613998633138793835596036784115160981457012509690328596381 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2222895087897798970670925445685068835420176768245762358862352148759949503709552889662615279472214910430464368008858537035154808437717584337 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G003082F01AtanDown) * q11EdgeS005G003082F01AtanP6) / (13 : Rat)) = N3.frac (2222895087897798970670925445685068835420176768245762358862352148759949503709552889662615279472214910430464368008858537035154808437717584337) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-51707794546497884883747323959228131572117222150025038042419659129015922626410588231933532409010557863262261899916150157969324265633 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (2222895087897798970670925445685068835420176768245762358862352148759949503709552889662615279472214910430464368008858537035154808437717584337 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-15627721975648307852819454779348854724820967946924030445119321577156525565988875723152079734762940768686972677338054865685250864285456190377576748707382097 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanH0) - (((-q11EdgeS005G003082F01AtanDown) * q11EdgeS005G003082F01AtanP6) / (13 : Rat))) = N3.frac (-15627721975648307852819454779348854724820967946924030445119321577156525565988875723152079734762940768686972677338054865685250864285456190377576748707382097) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-51707794546497884883747323959228131572117222150025038042419659129015922626410588231933532409010557863262261899916150157969324265633 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (2222895087897798970670925445685068835420176768245762358862352148759949503709552889662615279472214910430464368008858537035154808437717584337 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-15627721975646596223601773474141438112227790443920756909007772340140201554834330562034223379037900554921779071857023408121884043211939121175079706167442607 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanH0) + (((-q11EdgeS005G003082F01AtanDown) * q11EdgeS005G003082F01AtanP6) / (13 : Rat))) = N3.frac (-15627721975646596223601773474141438112227790443920756909007772340140201554834330562034223379037900554921779071857023408121884043211939121175079706167442607) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-106853471321 : Int) * 549755813888 - (-53426735661 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G003082F01AtanUp - q11EdgeS005G003082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-15627721975646596223601773474141438112227790443920756909007772340140201554834330562034223379037900554921779071857023408121884043211939121175079706167442607 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-15627721975499883187484627843149993418200645787217484169148639784832489710418343242765960468424336364287081268036645799664640201681818580325894404672945327 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanH0) + (((-q11EdgeS005G003082F01AtanDown) * q11EdgeS005G003082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G003082F01AtanUp - q11EdgeS005G003082F01AtanDown)) = N3.frac (-15627721975499883187484627843149993418200645787217484169148639784832489710418343242765960468424336364287081268036645799664640201681818580325894404672945327) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G003082F01AtanSeries.lo = N3.frac (-15627721975648307852819454779348854724820967946924030445119321577156525565988875723152079734762940768686972677338054865685250864285456190377576748707382097) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_833e1ca667df5676
  have hBridge53 : q11EdgeS005G003082F01AtanSeries.hi = N3.frac (-15627721975499883187484627843149993418200645787217484169148639784832489710418343242765960468424336364287081268036645799664640201681818580325894404672945327) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a99fff8781234504
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-15627721975648307852819454779348854724820967946924030445119321577156525565988875723152079734762940768686972677338054865685250864285456190377576748707382097 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-15627721975648307852819454779348854724820967946924030445119321577156525565988875723152079734762940768686972677338054865685250864285456190377576748707382097 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanH0) - (((-q11EdgeS005G003082F01AtanDown) * q11EdgeS005G003082F01AtanP6) / (13 : Rat))) = q11EdgeS005G003082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-15627721975499883187484627843149993418200645787217484169148639784832489710418343242765960468424336364287081268036645799664640201681818580325894404672945327 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-15627721975499883187484627843149993418200645787217484169148639784832489710418343242765960468424336364287081268036645799664640201681818580325894404672945327 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G003082F01AtanDown * q11EdgeS005G003082F01AtanH0) + (((-q11EdgeS005G003082F01AtanDown) * q11EdgeS005G003082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G003082F01AtanUp - q11EdgeS005G003082F01AtanDown)) = q11EdgeS005G003082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_94d61f8d42ad2145 : q11EdgeS005G003082F01AtanShifted.lo = N3.frac (5642368378976965894359363765677943520371477984529142178313502777749922698676854905920385641222671805087068308585207627893732666561735148112407229697221957710734604445567) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a5eff15d9bed26e : q11EdgeS005G003082F01AtanShifted.hi = N3.frac (1128473675798224154699969898699782108805561087398958363530435806258622503762704604669754785177850148646818472802765967543563701708294367161220012727870180462924585642829) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanShifted_exact : atanS q11EdgeS005G003082F01AtanReduced = q11EdgeS005G003082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082F01AtanReduced q11EdgeS005G003082F01AtanRatio q11EdgeS005G003082F01AtanIndex q11EdgeS005G003082F01AtanSeries q11EdgeS005G003082F01AtanShifted
    q11EdgeS005G003082F01AtanIndex_exact q11EdgeS005G003082F01AtanRatio_exact q11EdgeS005G003082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082F01AtanSeries.lo = N3.frac (-15627721975648307852819454779348854724820967946924030445119321577156525565988875723152079734762940768686972677338054865685250864285456190377576748707382097) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_833e1ca667df5676
  have hBridge9 : q11EdgeS005G003082F01AtanSeries.hi = N3.frac (-15627721975499883187484627843149993418200645787217484169148639784832489710418343242765960468424336364287081268036645799664640201681818580325894404672945327) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a99fff8781234504
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((463647609000806116214 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-15627721975648307852819454779348854724820967946924030445119321577156525565988875723152079734762940768686972677338054865685250864285456190377576748707382097 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (5642368378976965894359363765677943520371477984529142178313502777749922698676854905920385641222671805087068308585207627893732666561735148112407229697221957710734604445567 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G003082F01AtanSeries.lo) = N3.frac (5642368378976965894359363765677943520371477984529142178313502777749922698676854905920385641222671805087068308585207627893732666561735148112407229697221957710734604445567) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : ((463647609000806116215 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-15627721975499883187484627843149993418200645787217484169148639784832489710418343242765960468424336364287081268036645799664640201681818580325894404672945327 : Int) * 1000000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (1128473675798224154699969898699782108805561087398958363530435806258622503762704604669754785177850148646818472802765967543563701708294367161220012727870180462924585642829 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G003082F01AtanSeries.hi) = N3.frac (1128473675798224154699969898699782108805561087398958363530435806258622503762704604669754785177850148646818472802765967543563701708294367161220012727870180462924585642829) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082F01AtanShifted.lo = N3.frac (5642368378976965894359363765677943520371477984529142178313502777749922698676854905920385641222671805087068308585207627893732666561735148112407229697221957710734604445567) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94d61f8d42ad2145
  have hBridge21 : q11EdgeS005G003082F01AtanShifted.hi = N3.frac (1128473675798224154699969898699782108805561087398958363530435806258622503762704604669754785177850148646818472802765967543563701708294367161220012727870180462924585642829) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a5eff15d9bed26e
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (5642368378976965894359363765677943520371477984529142178313502777749922698676854905920385641222671805087068308585207627893732666561735148112407229697221957710734604445567 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (5642368378976965894359363765677943520371477984529142178313502777749922698676854905920385641222671805087068308585207627893732666561735148112407229697221957710734604445567 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G003082F01AtanSeries.lo) = q11EdgeS005G003082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt27 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt28 : (1128473675798224154699969898699782108805561087398958363530435806258622503762704604669754785177850148646818472802765967543563701708294367161220012727870180462924585642829 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (1128473675798224154699969898699782108805561087398958363530435806258622503762704604669754785177850148646818472802765967543563701708294367161220012727870180462924585642829 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G003082F01AtanSeries.hi) = q11EdgeS005G003082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c16c73eb552688ff : q11EdgeS005G003082F01AtanPositive.lo = N3.frac (3704545191568833331021553002080090365680581910967579463218984584423263754705991486703234904095797552568183201959740103505579347057174569680873956785562758936674130580659) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55ad0852bc964ef5 : q11EdgeS005G003082F01AtanPositive.hi = N3.frac (18522725957858321534325170622501204900640479563045650573207244633894773482823795178429731964790085725867704407606807169521360712848440995286206455990680402637205966608513) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F01AtanPositive_exact : atanP q11EdgeS005G003082F01AtanMagnitude = q11EdgeS005G003082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082F01AtanMagnitude q11EdgeS005G003082F01AtanReduced q11EdgeS005G003082F01AtanShifted q11EdgeS005G003082F01AtanPositive
    q11EdgeS005G003082F01AtanReduced_exact q11EdgeS005G003082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F01AtanMagnitude = N3.frac (23855091101873593295149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9163955391050000000000 < (23855091101873593295149 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G003082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G003082F01AtanShifted.lo = N3.frac (5642368378976965894359363765677943520371477984529142178313502777749922698676854905920385641222671805087068308585207627893732666561735148112407229697221957710734604445567) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94d61f8d42ad2145
  have hBridge24 : q11EdgeS005G003082F01AtanShifted.hi = N3.frac (1128473675798224154699969898699782108805561087398958363530435806258622503762704604669754785177850148646818472802765967543563701708294367161220012727870180462924585642829) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a5eff15d9bed26e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt32 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) - (1128473675798224154699969898699782108805561087398958363530435806258622503762704604669754785177850148646818472802765967543563701708294367161220012727870180462924585642829 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (3704545191568833331021553002080090365680581910967579463218984584423263754705991486703234904095797552568183201959740103505579347057174569680873956785562758936674130580659 : Int) * 100000000000000000000 * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082F01AtanShifted.hi) = N3.frac (3704545191568833331021553002080090365680581910967579463218984584423263754705991486703234904095797552568183201959740103505579347057174569680873956785562758936674130580659) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (5642368378976965894359363765677943520371477984529142178313502777749922698676854905920385641222671805087068308585207627893732666561735148112407229697221957710734604445567 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (18522725957858321534325170622501204900640479563045650573207244633894773482823795178429731964790085725867704407606807169521360712848440995286206455990680402637205966608513 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082F01AtanShifted.lo) = N3.frac (18522725957858321534325170622501204900640479563045650573207244633894773482823795178429731964790085725867704407606807169521360712848440995286206455990680402637205966608513) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G003082F01AtanPositive.lo = N3.frac (3704545191568833331021553002080090365680581910967579463218984584423263754705991486703234904095797552568183201959740103505579347057174569680873956785562758936674130580659) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c16c73eb552688ff
  have hBridge46 : q11EdgeS005G003082F01AtanPositive.hi = N3.frac (18522725957858321534325170622501204900640479563045650573207244633894773482823795178429731964790085725867704407606807169521360712848440995286206455990680402637205966608513) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55ad0852bc964ef5
  have hInt47 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (3704545191568833331021553002080090365680581910967579463218984584423263754705991486703234904095797552568183201959740103505579347057174569680873956785562758936674130580659 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (3704545191568833331021553002080090365680581910967579463218984584423263754705991486703234904095797552568183201959740103505579347057174569680873956785562758936674130580659 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082F01AtanShifted.hi) = q11EdgeS005G003082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (18522725957858321534325170622501204900640479563045650573207244633894773482823795178429731964790085725867704407606807169521360712848440995286206455990680402637205966608513 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (18522725957858321534325170622501204900640479563045650573207244633894773482823795178429731964790085725867704407606807169521360712848440995286206455990680402637205966608513 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082F01AtanShifted.lo) = q11EdgeS005G003082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G003082F01AtanValue_exact : atanI q11EdgeS005G003082F01AtanArgument = q11EdgeS005G003082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082F01AtanArgument q11EdgeS005G003082F01AtanMagnitude q11EdgeS005G003082F01AtanPositive q11EdgeS005G003082F01AtanValue
    q11EdgeS005G003082F01AtanMagnitude_exact q11EdgeS005G003082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F01AtanArgument = N3.frac (23855091101873593295149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9163955391050000000000 ≤ (23855091101873593295149 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082F01AtanPositive.lo = N3.frac (3704545191568833331021553002080090365680581910967579463218984584423263754705991486703234904095797552568183201959740103505579347057174569680873956785562758936674130580659) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c16c73eb552688ff
  have hBridge10 : q11EdgeS005G003082F01AtanPositive.hi = N3.frac (18522725957858321534325170622501204900640479563045650573207244633894773482823795178429731964790085725867704407606807169521360712848440995286206455990680402637205966608513) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55ad0852bc964ef5
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1323841862182 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) ≤ (3704545191568833331021553002080090365680581910967579463218984584423263754705991486703234904095797552568183201959740103505579347057174569680873956785562758936674130580659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 565268767325413894484060072153447290072869811763656108370029456321837982911442648097423080918486938098600827939369627716942421320641531295517968728864218409957152784384 rfl
  have hInt13 : (3704545191568833331021553002080090365680581910967579463218984584423263754705991486703234904095797552568183201959740103505579347057174569680873956785562758936674130580659 : Int) * 1099511627776 < ((1323841862182 : Int)+1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2511526603866028048765642157530697420872948517646939457916755643084928402869318347093150614260890748676524595373888739808811103508865002702361628736735781590042847215615 rfl
  have hBridge14 : (rdn q11EdgeS005G003082F01AtanPositive.lo) = N3.frac (1323841862182) 1099511627776 := root129_rdn_cert (1323841862182 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1323841862184 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (18522725957858321534325170622501204900640479563045650573207244633894773482823795178429731964790085725867704407606807169521360712848440995286206455990680402637205966608513 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3005821269972177308708442583710027202899721523099997294531671086135772381588018269912039198077521424119752445077689583594788547431773014901359772393415526305630768857087 rfl
  have hInt17 : (18522725957858321534325170622501204900640479563045650573207244633894773482823795178429731964790085725867704407606807169521360712848440995286206455990680402637205966608513 : Int) * 1099511627776 ≤ (1323841862184 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12378155585985032407540068564710696351829370123952980536902254410898059547315786706040829277819367009755874671488602254033979076715759655088038214934584473694369231142912 rfl
  have hBridge18 : (rup q11EdgeS005G003082F01AtanPositive.hi) = N3.frac (1323841862184) 1099511627776 := root129_rup_cert (1323841862184 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082F01AtanValue.lo = N3.frac (661920931091) (549755813888) := by simp only [q11EdgeS005G003082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082F01AtanValue.hi = N3.frac (165480232773) (137438953472) := by simp only [q11EdgeS005G003082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1323841862182 : Int) * 549755813888 = (661920931091 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082F01AtanPositive.lo) = q11EdgeS005G003082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1323841862184 : Int) * 137438953472 = (165480232773 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082F01AtanPositive.hi) = q11EdgeS005G003082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082F01 : EV := ⟨⟨((1914959581479 : Rat) / 1099511627776), ((1914959581485 : Rat) / 1099511627776)⟩, ⟨((78089421323 : Rat) / 68719476736), ((1249430741169 : Rat) / 1099511627776)⟩, ⟨((661920931091 : Rat) / 549755813888), ((165480232773 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G003082F01AtU_exact : edge q11EdgeS005G003082F01U q11EdgeS005G003082Y = q11EdgeS005G003082F01 := by
  refine q11Edge082_exact q11EdgeS005G003082F01U q11EdgeS005G003082Y q11EdgeS005G003082F01LogArgument q11EdgeS005G003082F01AtanArgument q11EdgeS005G003082F01LogValue q11EdgeS005G003082F01AtanValue q11EdgeS005G003082F01
    q11EdgeS005G003082F01LogArgument_exact q11EdgeS005G003082F01AtanArgument_exact q11EdgeS005G003082F01LogValue_exact q11EdgeS005G003082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F01U = N3.frac (23855091101873593295149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 8202764188675058005000 ≤ (23855091101873593295149 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082F01LogValue.lo = N3.frac (78089421323) (34359738368) := by simp only [q11EdgeS005G003082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082F01LogValue.hi = N3.frac (1249430741169) (549755813888) := by simp only [q11EdgeS005G003082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (78089421323 : Int) * (68719476736 : Int) = (78089421323 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.lo) = N3.frac (78089421323) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1249430741169 : Int) * (1099511627776 : Int) = (1249430741169 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.hi) = N3.frac (1249430741169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082F01AtanValue.lo = N3.frac (661920931091) (549755813888) := by simp only [q11EdgeS005G003082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082F01AtanValue.hi = N3.frac (165480232773) (137438953472) := by simp only [q11EdgeS005G003082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((78089421323 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (9369944587 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.lo) - (1 : Rat)) = N3.frac (9369944587) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (563689662834549563238048071680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (23855091101873593295149 : Int) * (9369944587 : Int) * (563689662834549563238048071680000 : Int) = (223520881742392341054120865908463 : Int) * 8202764188675058005000 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.lo) - (1 : Rat))) = N3.frac (223520881742392341054120865908463) (563689662834549563238048071680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (661920931091 : Int) * (7046120785431869540475600896 : Int) = (9477834195187820325211796875 : Int) * 1640552837735011601 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082F01AtanValue.lo) = N3.frac (9477834195187820325211796875) (7046120785431869540475600896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (563689662834549563238048071680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (563689662834549563238048071680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((223520881742392341054120865908463 : Int) * 7046120785431869540475600896 + (9477834195187820325211796875 : Int) * 563689662834549563238048071680000) * (563689662834549563238048071680000 : Int) = (981747617357417967071064615908463 : Int) * 563689662834549563238048071680000 * 7046120785431869540475600896 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F01AtanValue.lo)) = N3.frac (981747617357417967071064615908463) (563689662834549563238048071680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1249430741169 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (149919113393 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.hi) - (1 : Rat)) = N3.frac (149919113393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (23855091101873593295149 : Int) * (149919113393 : Int) * (9019034605352793011808769146880000 : Int) = (3576334107902132547967807447830557 : Int) * 8202764188675058005000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.hi) - (1 : Rat))) = N3.frac (3576334107902132547967807447830557) (9019034605352793011808769146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1761530196357967385118900224 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (165480232773 : Int) * (1761530196357967385118900224 : Int) = (2369458548800534751377578125 : Int) * 1640552837735011601 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082F01AtanValue.hi) = N3.frac (2369458548800534751377578125) (1761530196357967385118900224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1761530196357967385118900224 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3576334107902132547967807447830557 : Int) * 1761530196357967385118900224 + (2369458548800534751377578125 : Int) * 9019034605352793011808769146880000) * (9019034605352793011808769146880000 : Int) = (15707961877760870475021007447830557 : Int) * 9019034605352793011808769146880000 * 1761530196357967385118900224 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F01AtanValue.hi)) = N3.frac (15707961877760870475021007447830557) (9019034605352793011808769146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (563689662834549563238048071680000 : Nat) := by decide +kernel
  have hInt79 : (1914959581479 : Int) * 563689662834549563238048071680000 ≤ (981747617357417967071064615908463 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (981747617357417967071064615908463 : Int) * 1099511627776 < ((1914959581479 : Int)+1) * 563689662834549563238048071680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F01AtanValue.lo))) = N3.frac (1914959581479) 1099511627776 := root129_rdn_cert (1914959581479 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (9019034605352793011808769146880000 : Nat) := by decide +kernel
  have hInt83 : ((1914959581485 : Int)-1) * 9019034605352793011808769146880000 < (15707961877760870475021007447830557 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (15707961877760870475021007447830557 : Int) * 1099511627776 ≤ (1914959581485 : Int) * 9019034605352793011808769146880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F01AtanValue.hi))) = N3.frac (1914959581485) 1099511627776 := root129_rup_cert (1914959581485 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082F01.g.lo = N3.frac (1914959581479) (1099511627776) := by simp only [q11EdgeS005G003082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1914959581479 : Int) * 1099511627776 = (1914959581479 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F01AtanValue.lo))) = q11EdgeS005G003082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082F01.g.hi = N3.frac (1914959581485) (1099511627776) := by simp only [q11EdgeS005G003082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1914959581485 : Int) * 1099511627776 = (1914959581485 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F01AtanValue.hi))) = q11EdgeS005G003082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082F01.l.lo = N3.frac (78089421323) (68719476736) := by simp only [q11EdgeS005G003082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (78089421323 : Int) * 68719476736 = (78089421323 : Int) * 68719476736 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.lo) = q11EdgeS005G003082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082F01.l.hi = N3.frac (1249430741169) (1099511627776) := by simp only [q11EdgeS005G003082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1249430741169 : Int) * 1099511627776 = (1249430741169 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F01LogValue.hi) = q11EdgeS005G003082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082F01.a.lo = N3.frac (661920931091) (549755813888) := by simp only [q11EdgeS005G003082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (661920931091 : Int) * 549755813888 = (661920931091 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082F01AtanValue.lo = q11EdgeS005G003082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082F01.a.hi = N3.frac (165480232773) (137438953472) := by simp only [q11EdgeS005G003082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (165480232773 : Int) * 137438953472 = (165480232773 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082F01AtanValue.hi = q11EdgeS005G003082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082F01_exact : edge (q11EdgeS005G003082X + frequencyEdge 1) q11EdgeS005G003082Y = q11EdgeS005G003082F01 := by
  rw [q11EdgeS005G003082F01U_exact]
  exact q11EdgeS005G003082F01AtU_exact

end Li2Lean.P0.Q11Data
end
