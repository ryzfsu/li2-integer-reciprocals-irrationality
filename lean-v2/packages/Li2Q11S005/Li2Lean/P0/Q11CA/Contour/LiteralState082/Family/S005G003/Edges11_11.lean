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

def q11EdgeS005G003082F02U : Rat := ((32057855290548651300149 : Rat) / 8202764188675058005000)
def q11EdgeS005G003082F02LogArgument : Rat := ((1111684164238912510490097513125575188087422201 : Rat) / 67285340335009982600929153190114580025000000)
def q11EdgeS005G003082F02AtanArgument : Rat := ((32057855290548651300149 : Rat) / 9163955391050000000000)
theorem q11EdgeS005G003082F02U_exact : q11EdgeS005G003082X + frequencyEdge 2 = q11EdgeS005G003082F02U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 2 + (5 : Int) * 8202764188675058005000) * (8202764188675058005000 : Int) = (32057855290548651300149 : Int) * 8202764188675058005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X + frequencyEdge 2) = N3.frac (32057855290548651300149) (8202764188675058005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082F02U = N3.frac (32057855290548651300149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (32057855290548651300149 : Int) * 8202764188675058005000 = (32057855290548651300149 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X + frequencyEdge 2) = q11EdgeS005G003082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082F02LogArgument_exact : q11EdgeS005G003082F02U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082F02LogArgument := by
  have hBridge1 : q11EdgeS005G003082F02U = N3.frac (32057855290548651300149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32057855290548651300149 : Int) * (32057855290548651300149 : Int) * (67285340335009982600929153190114580025000000 : Int) = (1027706085829758152069995013125575188087422201 : Int) * 8202764188675058005000 * 8202764188675058005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F02U * q11EdgeS005G003082F02U) = N3.frac (1027706085829758152069995013125575188087422201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02U ^ 2) = (q11EdgeS005G003082F02U * q11EdgeS005G003082F02U) := pow_two q11EdgeS005G003082F02U
  have hBridge8 : (q11EdgeS005G003082F02U ^ 2) = N3.frac (1027706085829758152069995013125575188087422201) (67285340335009982600929153190114580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1027706085829758152069995013125575188087422201 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 67285340335009982600929153190114580025000000) * (67285340335009982600929153190114580025000000 : Int) = (1111684164238912510490097513125575188087422201 : Int) * 67285340335009982600929153190114580025000000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082F02U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (1111684164238912510490097513125575188087422201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082F02LogArgument = N3.frac (1111684164238912510490097513125575188087422201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1111684164238912510490097513125575188087422201 : Int) * 67285340335009982600929153190114580025000000 = (1111684164238912510490097513125575188087422201 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082F02U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082F02AtanArgument_exact : q11EdgeS005G003082F02U / q11EdgeS005G003082Y = q11EdgeS005G003082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G003082F02U = N3.frac (32057855290548651300149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32057855290548651300149 : Int) * 1640552837735011601 * (9163955391050000000000 : Int) = (32057855290548651300149 : Int) * 8202764188675058005000 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F02U / q11EdgeS005G003082Y) = N3.frac (32057855290548651300149) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082F02AtanArgument = N3.frac (32057855290548651300149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (32057855290548651300149 : Int) * 9163955391050000000000 = (32057855290548651300149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082F02U / q11EdgeS005G003082Y) = q11EdgeS005G003082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082F02LogK : Int := 4
def q11EdgeS005G003082F02LogDown : Rat := ((567689437861 : Rat) / 549755813888)
def q11EdgeS005G003082F02LogUp : Rat := ((1135378875723 : Rat) / 1099511627776)
def q11EdgeS005G003082F02LogY : Rat := ((17933623973 : Rat) / 1117445251749)
theorem q11EdgeS005G003082F02LogK_exact : logRed q11EdgeS005G003082F02LogArgument = q11EdgeS005G003082F02LogK := by
  have hBridge1 : q11EdgeS005G003082F02LogArgument = N3.frac (1111684164238912510490097513125575188087422201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (67285340335009982600929153190114580025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (26195207623065128715305131612493199017417801 : Int) * 1111684164238912510490097513125575188087422201 + (-432795574021341198941902480894116592015955580 : Int) * 67285340335009982600929153190114580025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082F02LogArgument.num = (1111684164238912510490097513125575188087422201 : Int) ∧ q11EdgeS005G003082F02LogArgument.den = (67285340335009982600929153190114580025000000 : Nat) := N3.canonical hInt2 (26195207623065128715305131612493199017417801) (-432795574021341198941902480894116592015955580) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1111684164238912510490097513125575188087422201 := by decide +kernel
  have hInt6 : (1111684164238912510490097513125575188087422201 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1111684164238912510490097513125575188087422201 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 67285340335009982600929153190114580025000000 := by decide +kernel
  have hInt9 : (67285340335009982600929153190114580025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 67285340335009982600929153190114580025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1076565445360159721614866451041833280400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1111684164238912510490097513125575188087422201 : Int) * 1 * (1076565445360159721614866451041833280400000000 : Int) = (1111684164238912510490097513125575188087422201 : Int) * 67285340335009982600929153190114580025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082F02LogArgument / pow2z (4 : Int)) = N3.frac (1111684164238912510490097513125575188087422201) (1076565445360159721614866451041833280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1076565445360159721614866451041833280400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1111684164238912510490097513125575188087422201 : Int) * 3 ≤ (4 : Int) * 1076565445360159721614866451041833280400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1076565445360159721614866451041833280400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1076565445360159721614866451041833280400000000 ≤ (1111684164238912510490097513125575188087422201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 145 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1111684164238912510490097513125575188087422201 : Int) - (Nat.log2 67285340335009982600929153190114580025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G003082F02LogDown_exact : rdn (q11EdgeS005G003082F02LogArgument / pow2z q11EdgeS005G003082F02LogK) = q11EdgeS005G003082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G003082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G003082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F02LogArgument = N3.frac (1111684164238912510490097513125575188087422201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1076565445360159721614866451041833280400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1111684164238912510490097513125575188087422201 : Int) * 1 * (1076565445360159721614866451041833280400000000 : Int) = (1111684164238912510490097513125575188087422201 : Int) * 67285340335009982600929153190114580025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F02LogArgument / pow2z q11EdgeS005G003082F02LogK) = N3.frac (1111684164238912510490097513125575188087422201) (1076565445360159721614866451041833280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1076565445360159721614866451041833280400000000 : Nat) := by decide +kernel
  have hInt17 : (1135378875722 : Int) * 1076565445360159721614866451041833280400000000 ≤ (1111684164238912510490097513125575188087422201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1111684164238912510490097513125575188087422201 : Int) * 1099511627776 < ((1135378875722 : Int)+1) * 1076565445360159721614866451041833280400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082F02LogArgument / pow2z q11EdgeS005G003082F02LogK)) = N3.frac (1135378875722) 1099511627776 := root129_rdn_cert (1135378875722 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082F02LogDown = N3.frac (567689437861) (549755813888) := by simp only [q11EdgeS005G003082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1135378875722 : Int) * 549755813888 = (567689437861 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082F02LogArgument / pow2z q11EdgeS005G003082F02LogK)) = q11EdgeS005G003082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082F02LogUp_exact : rup (q11EdgeS005G003082F02LogArgument / pow2z q11EdgeS005G003082F02LogK) = q11EdgeS005G003082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G003082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G003082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F02LogArgument = N3.frac (1111684164238912510490097513125575188087422201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1076565445360159721614866451041833280400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1111684164238912510490097513125575188087422201 : Int) * 1 * (1076565445360159721614866451041833280400000000 : Int) = (1111684164238912510490097513125575188087422201 : Int) * 67285340335009982600929153190114580025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F02LogArgument / pow2z q11EdgeS005G003082F02LogK) = N3.frac (1111684164238912510490097513125575188087422201) (1076565445360159721614866451041833280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1076565445360159721614866451041833280400000000 : Nat) := by decide +kernel
  have hInt17 : ((1135378875723 : Int)-1) * 1076565445360159721614866451041833280400000000 < (1111684164238912510490097513125575188087422201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1111684164238912510490097513125575188087422201 : Int) * 1099511627776 ≤ (1135378875723 : Int) * 1076565445360159721614866451041833280400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082F02LogArgument / pow2z q11EdgeS005G003082F02LogK)) = N3.frac (1135378875723) 1099511627776 := root129_rup_cert (1135378875723 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082F02LogUp = N3.frac (1135378875723) (1099511627776) := by simp only [q11EdgeS005G003082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1135378875723 : Int) * 1099511627776 = (1135378875723 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082F02LogArgument / pow2z q11EdgeS005G003082F02LogK)) = q11EdgeS005G003082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082F02LogY_exact : logCoordinate q11EdgeS005G003082F02LogDown = q11EdgeS005G003082F02LogY := by
  have hBridge1 : q11EdgeS005G003082F02LogDown = N3.frac (567689437861) (549755813888) := by simp only [q11EdgeS005G003082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((567689437861 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (17933623973 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082F02LogDown - (1 : Rat)) = N3.frac (17933623973) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((567689437861 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1117445251749 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082F02LogDown + (1 : Rat)) = N3.frac (1117445251749) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17933623973 : Int) * 549755813888 * (1117445251749 : Int) = (17933623973 : Int) * 549755813888 * (1117445251749 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082F02LogDown - (1 : Rat)) / (q11EdgeS005G003082F02LogDown + (1 : Rat))) = N3.frac (17933623973) (1117445251749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082F02LogDown = ((q11EdgeS005G003082F02LogDown - (1 : Rat)) / (q11EdgeS005G003082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082F02LogDown = N3.frac (17933623973) (1117445251749) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17933623973 : Int) * 1117445251749 = (17933623973 : Int) * 1117445251749 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082F02LogDown = q11EdgeS005G003082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082F02LogH0 : Rat := ((389618266284477428929147396046462895358567915386654240888672781784948270386852863535154390825037273315462734630118746852324 : Rat) / 389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795)
def q11EdgeS005G003082F02LogH1 : Rat := ((104014857337010196297312845555747875738193710165393939054525470669176500983802132923947973364790201 : Rat) / 311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795)
def q11EdgeS005G003082F02LogH2 : Rat := ((49981225966152829915051033870702231867112772532120941970374055184823428384 : Rat) / 249860152941294405342802799408066392730821702488401012531856072792061881795)
def q11EdgeS005G003082F02LogH3 : Rat := ((5718254213877953066441295172377787099506067614445 : Rat) / 40019760775475745803107094450324015399128373695359)
def q11EdgeS005G003082F02LogH4 : Rat := ((508830271519981129847836 : Rat) / 4578507599073415287716337)
def q11EdgeS005G003082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082F02LogP1 : Rat := ((321614868804960304729 : Rat) / 1248683890656385987559001)
def q11EdgeS005G003082F02LogP2 : Rat := ((103436123836431828949275313733404539763441 : Rat) / 1559211458784769317004172511051585015550456118001)
def q11EdgeS005G003082F02LogP3 : Rat := ((33266595397347650021880504305070948673178225435399464933612489 : Rat) / 1946962230711384976697164670712205657642766512896631266481995372405677001)
def q11EdgeS005G003082F02LogP4 : Rat := ((10699031714305660780242608703813799151193097337806904017301021409690710900240160481 : Rat) / 2431140373205728386535342906991721376911030771317125763532532262878093740532848647874730836236001)
def q11EdgeS005G003082F02LogP5 : Rat := ((3440967681136524632543223576566520315361343512029516021975341827269536389074488181293593008069623214649 : Rat) / 3035725819946347166743575884398624784908275544601994207460028524057595102632238210448752178002596266036615293504747795001)
def q11EdgeS005G003082F02LogP6 : Rat := ((1106666369330831852844434728135937324901220322516465460701610955323829763996213852362253297229834430180101460244071616775121 : Rat) / 3790661927816652261743688109004528752416893694064883429928708864671189386575833659294134211025296038729772422027587833007913790182252573140354001)
theorem q11EdgeS005G003082F02LogH6_exact : hsum (q11EdgeS005G003082F02LogY ^ 2) 6 0 = q11EdgeS005G003082F02LogH6 := by
  have hBridge1 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge8 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082F02LogH5_exact : hsum (q11EdgeS005G003082F02LogY ^ 2) 5 1 = q11EdgeS005G003082F02LogH5 := by
  have hBridge1 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge8 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (321614868804960304729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1248683890656385987559001 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH6)) = q11EdgeS005G003082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F02LogY ^ 2) 5 0 q11EdgeS005G003082F02LogH6 q11EdgeS005G003082F02LogH5 q11EdgeS005G003082F02LogH6_exact hBridge32
theorem q11EdgeS005G003082F02LogH4_exact : hsum (q11EdgeS005G003082F02LogY ^ 2) 4 2 = q11EdgeS005G003082F02LogH4 := by
  have hBridge1 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge8 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F02LogH4 = N3.frac (508830271519981129847836) (4578507599073415287716337) := by simp only [q11EdgeS005G003082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13735522797220245863149011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (321614868804960304729 : Int) * (1 : Int) * (13735522797220245863149011 : Int) = (321614868804960304729 : Int) * 1248683890656385987559001 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH5) = N3.frac (321614868804960304729) (13735522797220245863149011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13735522797220245863149011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4578507599073415287716337 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13735522797220245863149011 + (321614868804960304729 : Int) * 9) * (4578507599073415287716337 : Int) = (508830271519981129847836 : Int) * 9 * 13735522797220245863149011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH5)) = N3.frac (508830271519981129847836) (4578507599073415287716337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4578507599073415287716337 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4578507599073415287716337 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (508830271519981129847836 : Int) * 4578507599073415287716337 = (508830271519981129847836 : Int) * 4578507599073415287716337 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH5)) = q11EdgeS005G003082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F02LogY ^ 2) 4 1 q11EdgeS005G003082F02LogH5 q11EdgeS005G003082F02LogH4 q11EdgeS005G003082F02LogH5_exact hBridge32
theorem q11EdgeS005G003082F02LogH3_exact : hsum (q11EdgeS005G003082F02LogY ^ 2) 3 3 = q11EdgeS005G003082F02LogH3 := by
  have hBridge1 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge8 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F02LogH3 = N3.frac (5718254213877953066441295172377787099506067614445) (40019760775475745803107094450324015399128373695359) := by simp only [q11EdgeS005G003082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F02LogH4 = N3.frac (508830271519981129847836) (4578507599073415287716337) := by simp only [q11EdgeS005G003082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4578507599073415287716337 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5717108682210820829015299207189145057018339099337 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (321614868804960304729 : Int) * (508830271519981129847836 : Int) * (5717108682210820829015299207189145057018339099337 : Int) = (163647381018891060856566455520291783961216444 : Int) * 1248683890656385987559001 * 4578507599073415287716337 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH4) = N3.frac (163647381018891060856566455520291783961216444) (5717108682210820829015299207189145057018339099337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5717108682210820829015299207189145057018339099337 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40019760775475745803107094450324015399128373695359 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5717108682210820829015299207189145057018339099337 + (163647381018891060856566455520291783961216444 : Int) * 7) * (40019760775475745803107094450324015399128373695359 : Int) = (5718254213877953066441295172377787099506067614445 : Int) * 7 * 5717108682210820829015299207189145057018339099337 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH4)) = N3.frac (5718254213877953066441295172377787099506067614445) (40019760775475745803107094450324015399128373695359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40019760775475745803107094450324015399128373695359 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40019760775475745803107094450324015399128373695359 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5718254213877953066441295172377787099506067614445 : Int) * 40019760775475745803107094450324015399128373695359 = (5718254213877953066441295172377787099506067614445 : Int) * 40019760775475745803107094450324015399128373695359 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH4)) = q11EdgeS005G003082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F02LogY ^ 2) 3 2 q11EdgeS005G003082F02LogH4 q11EdgeS005G003082F02LogH3 q11EdgeS005G003082F02LogH4_exact hBridge32
theorem q11EdgeS005G003082F02LogH2_exact : hsum (q11EdgeS005G003082F02LogY ^ 2) 2 4 = q11EdgeS005G003082F02LogH2 := by
  have hBridge1 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge8 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F02LogH2 = N3.frac (49981225966152829915051033870702231867112772532120941970374055184823428384) (249860152941294405342802799408066392730821702488401012531856072792061881795) := by simp only [q11EdgeS005G003082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F02LogH3 = N3.frac (5718254213877953066441295172377787099506067614445) (40019760775475745803107094450324015399128373695359) := by simp only [q11EdgeS005G003082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40019760775475745803107094450324015399128373695359 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49972030588258881068560559881613278546164340497680202506371214558412376359 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (321614868804960304729 : Int) * (5718254213877953066441295172377787099506067614445 : Int) * (49972030588258881068560559881613278546164340497680202506371214558412376359 : Int) = (1839075578789769298094797817790664189686406888147892800568125282210405 : Int) * 1248683890656385987559001 * 40019760775475745803107094450324015399128373695359 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH3) = N3.frac (1839075578789769298094797817790664189686406888147892800568125282210405) (49972030588258881068560559881613278546164340497680202506371214558412376359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49972030588258881068560559881613278546164340497680202506371214558412376359 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (249860152941294405342802799408066392730821702488401012531856072792061881795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49972030588258881068560559881613278546164340497680202506371214558412376359 + (1839075578789769298094797817790664189686406888147892800568125282210405 : Int) * 5) * (249860152941294405342802799408066392730821702488401012531856072792061881795 : Int) = (49981225966152829915051033870702231867112772532120941970374055184823428384 : Int) * 5 * 49972030588258881068560559881613278546164340497680202506371214558412376359 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH3)) = N3.frac (49981225966152829915051033870702231867112772532120941970374055184823428384) (249860152941294405342802799408066392730821702488401012531856072792061881795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249860152941294405342802799408066392730821702488401012531856072792061881795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (249860152941294405342802799408066392730821702488401012531856072792061881795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49981225966152829915051033870702231867112772532120941970374055184823428384 : Int) * 249860152941294405342802799408066392730821702488401012531856072792061881795 = (49981225966152829915051033870702231867112772532120941970374055184823428384 : Int) * 249860152941294405342802799408066392730821702488401012531856072792061881795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH3)) = q11EdgeS005G003082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F02LogY ^ 2) 2 3 q11EdgeS005G003082F02LogH3 q11EdgeS005G003082F02LogH2 q11EdgeS005G003082F02LogH3_exact hBridge32
theorem q11EdgeS005G003082F02LogH1_exact : hsum (q11EdgeS005G003082F02LogY ^ 2) 1 5 = q11EdgeS005G003082F02LogH1 := by
  have hBridge1 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge8 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F02LogH1 = N3.frac (104014857337010196297312845555747875738193710165393939054525470669176500983802132923947973364790201) (311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795) := by simp only [q11EdgeS005G003082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F02LogH2 = N3.frac (49981225966152829915051033870702231867112772532120941970374055184823428384) (249860152941294405342802799408066392730821702488401012531856072792061881795) := by simp only [q11EdgeS005G003082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (249860152941294405342802799408066392730821702488401012531856072792061881795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (321614868804960304729 : Int) * (49981225966152829915051033870702231867112772532120941970374055184823428384 : Int) * (311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 : Int) = (16074705431815317745398978879794614777393836828003614522701646058046527674718542640043148027936 : Int) * 1248683890656385987559001 * 249860152941294405342802799408066392730821702488401012531856072792061881795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH2) = N3.frac (16074705431815317745398978879794614777393836828003614522701646058046527674718542640043148027936) (311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 + (16074705431815317745398978879794614777393836828003614522701646058046527674718542640043148027936 : Int) * 3) * (311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 : Int) = (104014857337010196297312845555747875738193710165393939054525470669176500983802132923947973364790201 : Int) * 3 * 311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH2)) = N3.frac (104014857337010196297312845555747875738193710165393939054525470669176500983802132923947973364790201) (311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (104014857337010196297312845555747875738193710165393939054525470669176500983802132923947973364790201 : Int) * 311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 = (104014857337010196297312845555747875738193710165393939054525470669176500983802132923947973364790201 : Int) * 311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH2)) = q11EdgeS005G003082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F02LogY ^ 2) 1 4 q11EdgeS005G003082F02LogH2 q11EdgeS005G003082F02LogH1 q11EdgeS005G003082F02LogH2_exact hBridge32
theorem q11EdgeS005G003082F02LogH0_exact : hsum (q11EdgeS005G003082F02LogY ^ 2) 0 6 = q11EdgeS005G003082F02LogH0 := by
  have hBridge1 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge8 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F02LogH0 = N3.frac (389618266284477428929147396046462895358567915386654240888672781784948270386852863535154390825037273315462734630118746852324) (389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795) := by simp only [q11EdgeS005G003082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F02LogH1 = N3.frac (104014857337010196297312845555747875738193710165393939054525470669176500983802132923947973364790201) (311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795) := by simp only [q11EdgeS005G003082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (321614868804960304729 : Int) * (104014857337010196297312845555747875738193710165393939054525470669176500983802132923947973364790201 : Int) * (389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 : Int) = (33452724696209197055157548639381295339220496064984264635787864223565549048959860897861314704085840763771963676113160529 : Int) * 1248683890656385987559001 * 311996347894735142938702339730604243370248948985697806320008307069355363368382243143923790650286795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH1) = N3.frac (33452724696209197055157548639381295339220496064984264635787864223565549048959860897861314704085840763771963676113160529) (389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 + (33452724696209197055157548639381295339220496064984264635787864223565549048959860897861314704085840763771963676113160529 : Int) * 1) * (389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 : Int) = (389618266284477428929147396046462895358567915386654240888672781784948270386852863535154390825037273315462734630118746852324 : Int) * 1 * 389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH1)) = N3.frac (389618266284477428929147396046462895358567915386654240888672781784948270386852863535154390825037273315462734630118746852324) (389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (389618266284477428929147396046462895358567915386654240888672781784948270386852863535154390825037273315462734630118746852324 : Int) * 389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 = (389618266284477428929147396046462895358567915386654240888672781784948270386852863535154390825037273315462734630118746852324 : Int) * 389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082F02LogY ^ 2) * q11EdgeS005G003082F02LogH1)) = q11EdgeS005G003082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F02LogY ^ 2) 0 5 q11EdgeS005G003082F02LogH1 q11EdgeS005G003082F02LogH0 q11EdgeS005G003082F02LogH1_exact hBridge32
theorem q11EdgeS005G003082F02LogP0_exact : (q11EdgeS005G003082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082F02LogP0 := by
  have hBridge1 : q11EdgeS005G003082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082F02LogP1_exact : (q11EdgeS005G003082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082F02LogP1 := by
  have hBridge1 : q11EdgeS005G003082F02LogP1 = N3.frac (321614868804960304729) (1248683890656385987559001) := by simp only [q11EdgeS005G003082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge10 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (321614868804960304729 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1 * 1248683890656385987559001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F02LogP0 * (q11EdgeS005G003082F02LogY ^ 2)) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (321614868804960304729 : Int) * 1248683890656385987559001 = (321614868804960304729 : Int) * 1248683890656385987559001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F02LogP0 * (q11EdgeS005G003082F02LogY ^ 2)) = q11EdgeS005G003082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F02LogY ^ 2) 0 q11EdgeS005G003082F02LogP0 q11EdgeS005G003082F02LogP1 q11EdgeS005G003082F02LogP0_exact hBridge19
theorem q11EdgeS005G003082F02LogP2_exact : (q11EdgeS005G003082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082F02LogP2 := by
  have hBridge1 : q11EdgeS005G003082F02LogP2 = N3.frac (103436123836431828949275313733404539763441) (1559211458784769317004172511051585015550456118001) := by simp only [q11EdgeS005G003082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F02LogP1 = N3.frac (321614868804960304729) (1248683890656385987559001) := by simp only [q11EdgeS005G003082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge10 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge9.trans hBridge8
  have hInt11 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1559211458784769317004172511051585015550456118001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (321614868804960304729 : Int) * (321614868804960304729 : Int) * (1559211458784769317004172511051585015550456118001 : Int) = (103436123836431828949275313733404539763441 : Int) * 1248683890656385987559001 * 1248683890656385987559001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F02LogP1 * (q11EdgeS005G003082F02LogY ^ 2)) = N3.frac (103436123836431828949275313733404539763441) (1559211458784769317004172511051585015550456118001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1559211458784769317004172511051585015550456118001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1559211458784769317004172511051585015550456118001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (103436123836431828949275313733404539763441 : Int) * 1559211458784769317004172511051585015550456118001 = (103436123836431828949275313733404539763441 : Int) * 1559211458784769317004172511051585015550456118001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F02LogP1 * (q11EdgeS005G003082F02LogY ^ 2)) = q11EdgeS005G003082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F02LogY ^ 2) 1 q11EdgeS005G003082F02LogP1 q11EdgeS005G003082F02LogP2 q11EdgeS005G003082F02LogP1_exact hBridge19
theorem q11EdgeS005G003082F02LogP3_exact : (q11EdgeS005G003082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082F02LogP3 := by
  have hBridge1 : q11EdgeS005G003082F02LogP3 = N3.frac (33266595397347650021880504305070948673178225435399464933612489) (1946962230711384976697164670712205657642766512896631266481995372405677001) := by simp only [q11EdgeS005G003082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F02LogP2 = N3.frac (103436123836431828949275313733404539763441) (1559211458784769317004172511051585015550456118001) := by simp only [q11EdgeS005G003082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge10 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge9.trans hBridge8
  have hInt11 : (1559211458784769317004172511051585015550456118001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1946962230711384976697164670712205657642766512896631266481995372405677001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (103436123836431828949275313733404539763441 : Int) * (321614868804960304729 : Int) * (1946962230711384976697164670712205657642766512896631266481995372405677001 : Int) = (33266595397347650021880504305070948673178225435399464933612489 : Int) * 1559211458784769317004172511051585015550456118001 * 1248683890656385987559001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F02LogP2 * (q11EdgeS005G003082F02LogY ^ 2)) = N3.frac (33266595397347650021880504305070948673178225435399464933612489) (1946962230711384976697164670712205657642766512896631266481995372405677001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1946962230711384976697164670712205657642766512896631266481995372405677001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1946962230711384976697164670712205657642766512896631266481995372405677001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33266595397347650021880504305070948673178225435399464933612489 : Int) * 1946962230711384976697164670712205657642766512896631266481995372405677001 = (33266595397347650021880504305070948673178225435399464933612489 : Int) * 1946962230711384976697164670712205657642766512896631266481995372405677001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F02LogP2 * (q11EdgeS005G003082F02LogY ^ 2)) = q11EdgeS005G003082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F02LogY ^ 2) 2 q11EdgeS005G003082F02LogP2 q11EdgeS005G003082F02LogP3 q11EdgeS005G003082F02LogP2_exact hBridge19
theorem q11EdgeS005G003082F02LogP4_exact : (q11EdgeS005G003082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082F02LogP4 := by
  have hBridge1 : q11EdgeS005G003082F02LogP4 = N3.frac (10699031714305660780242608703813799151193097337806904017301021409690710900240160481) (2431140373205728386535342906991721376911030771317125763532532262878093740532848647874730836236001) := by simp only [q11EdgeS005G003082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F02LogP3 = N3.frac (33266595397347650021880504305070948673178225435399464933612489) (1946962230711384976697164670712205657642766512896631266481995372405677001) := by simp only [q11EdgeS005G003082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge10 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge9.trans hBridge8
  have hInt11 : (1946962230711384976697164670712205657642766512896631266481995372405677001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2431140373205728386535342906991721376911030771317125763532532262878093740532848647874730836236001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33266595397347650021880504305070948673178225435399464933612489 : Int) * (321614868804960304729 : Int) * (2431140373205728386535342906991721376911030771317125763532532262878093740532848647874730836236001 : Int) = (10699031714305660780242608703813799151193097337806904017301021409690710900240160481 : Int) * 1946962230711384976697164670712205657642766512896631266481995372405677001 * 1248683890656385987559001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F02LogP3 * (q11EdgeS005G003082F02LogY ^ 2)) = N3.frac (10699031714305660780242608703813799151193097337806904017301021409690710900240160481) (2431140373205728386535342906991721376911030771317125763532532262878093740532848647874730836236001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2431140373205728386535342906991721376911030771317125763532532262878093740532848647874730836236001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2431140373205728386535342906991721376911030771317125763532532262878093740532848647874730836236001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10699031714305660780242608703813799151193097337806904017301021409690710900240160481 : Int) * 2431140373205728386535342906991721376911030771317125763532532262878093740532848647874730836236001 = (10699031714305660780242608703813799151193097337806904017301021409690710900240160481 : Int) * 2431140373205728386535342906991721376911030771317125763532532262878093740532848647874730836236001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F02LogP3 * (q11EdgeS005G003082F02LogY ^ 2)) = q11EdgeS005G003082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F02LogY ^ 2) 3 q11EdgeS005G003082F02LogP3 q11EdgeS005G003082F02LogP4 q11EdgeS005G003082F02LogP3_exact hBridge19
theorem q11EdgeS005G003082F02LogP5_exact : (q11EdgeS005G003082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082F02LogP5 := by
  have hBridge1 : q11EdgeS005G003082F02LogP5 = N3.frac (3440967681136524632543223576566520315361343512029516021975341827269536389074488181293593008069623214649) (3035725819946347166743575884398624784908275544601994207460028524057595102632238210448752178002596266036615293504747795001) := by simp only [q11EdgeS005G003082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F02LogP4 = N3.frac (10699031714305660780242608703813799151193097337806904017301021409690710900240160481) (2431140373205728386535342906991721376911030771317125763532532262878093740532848647874730836236001) := by simp only [q11EdgeS005G003082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge10 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge9.trans hBridge8
  have hInt11 : (2431140373205728386535342906991721376911030771317125763532532262878093740532848647874730836236001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3035725819946347166743575884398624784908275544601994207460028524057595102632238210448752178002596266036615293504747795001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10699031714305660780242608703813799151193097337806904017301021409690710900240160481 : Int) * (321614868804960304729 : Int) * (3035725819946347166743575884398624784908275544601994207460028524057595102632238210448752178002596266036615293504747795001 : Int) = (3440967681136524632543223576566520315361343512029516021975341827269536389074488181293593008069623214649 : Int) * 2431140373205728386535342906991721376911030771317125763532532262878093740532848647874730836236001 * 1248683890656385987559001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F02LogP4 * (q11EdgeS005G003082F02LogY ^ 2)) = N3.frac (3440967681136524632543223576566520315361343512029516021975341827269536389074488181293593008069623214649) (3035725819946347166743575884398624784908275544601994207460028524057595102632238210448752178002596266036615293504747795001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3035725819946347166743575884398624784908275544601994207460028524057595102632238210448752178002596266036615293504747795001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3035725819946347166743575884398624784908275544601994207460028524057595102632238210448752178002596266036615293504747795001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3440967681136524632543223576566520315361343512029516021975341827269536389074488181293593008069623214649 : Int) * 3035725819946347166743575884398624784908275544601994207460028524057595102632238210448752178002596266036615293504747795001 = (3440967681136524632543223576566520315361343512029516021975341827269536389074488181293593008069623214649 : Int) * 3035725819946347166743575884398624784908275544601994207460028524057595102632238210448752178002596266036615293504747795001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F02LogP4 * (q11EdgeS005G003082F02LogY ^ 2)) = q11EdgeS005G003082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F02LogY ^ 2) 4 q11EdgeS005G003082F02LogP4 q11EdgeS005G003082F02LogP5 q11EdgeS005G003082F02LogP4_exact hBridge19
theorem q11EdgeS005G003082F02LogP6_exact : (q11EdgeS005G003082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082F02LogP6 := by
  have hBridge1 : q11EdgeS005G003082F02LogP6 = N3.frac (1106666369330831852844434728135937324901220322516465460701610955323829763996213852362253297229834430180101460244071616775121) (3790661927816652261743688109004528752416893694064883429928708864671189386575833659294134211025296038729772422027587833007913790182252573140354001) := by simp only [q11EdgeS005G003082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F02LogP5 = N3.frac (3440967681136524632543223576566520315361343512029516021975341827269536389074488181293593008069623214649) (3035725819946347166743575884398624784908275544601994207460028524057595102632238210448752178002596266036615293504747795001) := by simp only [q11EdgeS005G003082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge10 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge9.trans hBridge8
  have hInt11 : (3035725819946347166743575884398624784908275544601994207460028524057595102632238210448752178002596266036615293504747795001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3790661927816652261743688109004528752416893694064883429928708864671189386575833659294134211025296038729772422027587833007913790182252573140354001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3440967681136524632543223576566520315361343512029516021975341827269536389074488181293593008069623214649 : Int) * (321614868804960304729 : Int) * (3790661927816652261743688109004528752416893694064883429928708864671189386575833659294134211025296038729772422027587833007913790182252573140354001 : Int) = (1106666369330831852844434728135937324901220322516465460701610955323829763996213852362253297229834430180101460244071616775121 : Int) * 3035725819946347166743575884398624784908275544601994207460028524057595102632238210448752178002596266036615293504747795001 * 1248683890656385987559001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F02LogP5 * (q11EdgeS005G003082F02LogY ^ 2)) = N3.frac (1106666369330831852844434728135937324901220322516465460701610955323829763996213852362253297229834430180101460244071616775121) (3790661927816652261743688109004528752416893694064883429928708864671189386575833659294134211025296038729772422027587833007913790182252573140354001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3790661927816652261743688109004528752416893694064883429928708864671189386575833659294134211025296038729772422027587833007913790182252573140354001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3790661927816652261743688109004528752416893694064883429928708864671189386575833659294134211025296038729772422027587833007913790182252573140354001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1106666369330831852844434728135937324901220322516465460701610955323829763996213852362253297229834430180101460244071616775121 : Int) * 3790661927816652261743688109004528752416893694064883429928708864671189386575833659294134211025296038729772422027587833007913790182252573140354001 = (1106666369330831852844434728135937324901220322516465460701610955323829763996213852362253297229834430180101460244071616775121 : Int) * 3790661927816652261743688109004528752416893694064883429928708864671189386575833659294134211025296038729772422027587833007913790182252573140354001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F02LogP5 * (q11EdgeS005G003082F02LogY ^ 2)) = q11EdgeS005G003082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F02LogY ^ 2) 5 q11EdgeS005G003082F02LogP5 q11EdgeS005G003082F02LogP6 q11EdgeS005G003082F02LogP5_exact hBridge19
def q11EdgeS005G003082F02LogPositive : QI := ⟨((3083788192215 : Rat) / 1099511627776), ((3083788192217 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G003082F02LogPositive_exact : logPos q11EdgeS005G003082F02LogArgument q11EdgeS005G003082F02LogK = q11EdgeS005G003082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082F02LogArgument q11EdgeS005G003082F02LogK q11EdgeS005G003082F02LogDown q11EdgeS005G003082F02LogUp q11EdgeS005G003082F02LogY q11EdgeS005G003082F02LogH0 q11EdgeS005G003082F02LogP6 q11EdgeS005G003082F02LogPositive
    q11EdgeS005G003082F02LogDown_exact q11EdgeS005G003082F02LogUp_exact q11EdgeS005G003082F02LogY_exact q11EdgeS005G003082F02LogH0_exact q11EdgeS005G003082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F02LogDown = N3.frac (567689437861) (549755813888) := by simp only [q11EdgeS005G003082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082F02LogUp = N3.frac (1135378875723) (1099511627776) := by simp only [q11EdgeS005G003082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082F02LogY = N3.frac (17933623973) (1117445251749) := by simp only [q11EdgeS005G003082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082F02LogH0 = N3.frac (389618266284477428929147396046462895358567915386654240888672781784948270386852863535154390825037273315462734630118746852324) (389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795) := by simp only [q11EdgeS005G003082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082F02LogP6 = N3.frac (1106666369330831852844434728135937324901220322516465460701610955323829763996213852362253297229834430180101460244071616775121) (3790661927816652261743688109004528752416893694064883429928708864671189386575833659294134211025296038729772422027587833007913790182252573140354001) := by simp only [q11EdgeS005G003082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (567689437861 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1117445251749 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1117445251749 ≤ (17933623973 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G003082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17933623973 : Int) * (389618266284477428929147396046462895358567915386654240888672781784948270386852863535154390825037273315462734630118746852324 : Int) * (435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455 : Int) = (6987267480558002057221161460189372402057403998326738058663219023571146032374550497517742311556099693348735689350834846387555977163252 : Int) * 1117445251749 * 389584813559781219732092238497823514063228694890589256624036993920724704837803903674256529510333187474698962666442633691795 := by decide +kernel
  have hBridge21 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogH0) = N3.frac (6987267480558002057221161460189372402057403998326738058663219023571146032374550497517742311556099693348735689350834846387555977163252) (435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (6987267480558002057221161460189372402057403998326738058663219023571146032374550497517742311556099693348735689350834846387555977163252 : Int) * (435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455 : Int) = (13974534961116004114442322920378744804114807996653476117326438047142292064749100995035484623112199386697471378701669692775111954326504 : Int) * 1 * 435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogH0)) = N3.frac (13974534961116004114442322920378744804114807996653476117326438047142292064749100995035484623112199386697471378701669692775111954326504) (435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3790661927816652261743688109004528752416893694064883429928708864671189386575833659294134211025296038729772422027587833007913790182252573140354001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4235857172224428652538565800678303385525604666164904251497024678405025196189489324489481697078155423405642998314095359078737597179495991184725912158424397749 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17933623973 : Int) * (1106666369330831852844434728135937324901220322516465460701610955323829763996213852362253297229834430180101460244071616775121 : Int) * (4235857172224428652538565800678303385525604666164904251497024678405025196189489324489481697078155423405642998314095359078737597179495991184725912158424397749 : Int) = (19846538531144278084202962880132383212674014632836076673264899628114865433773433023958388411499253227898662255005389177727178915575733 : Int) * 1117445251749 * 3790661927816652261743688109004528752416893694064883429928708864671189386575833659294134211025296038729772422027587833007913790182252573140354001 := by decide +kernel
  have hBridge31 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogP6) = N3.frac (19846538531144278084202962880132383212674014632836076673264899628114865433773433023958388411499253227898662255005389177727178915575733) (4235857172224428652538565800678303385525604666164904251497024678405025196189489324489481697078155423405642998314095359078737597179495991184725912158424397749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1117445251749 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (17933623973 : Int) * (17933623973 : Int) * (1248683890656385987559001 : Int) = (321614868804960304729 : Int) * 1117445251749 * 1117445251749 := by decide +kernel
  have hBridge36 : (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) = N3.frac (321614868804960304729) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G003082F02LogY ^ 2) = (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogY) := pow_two q11EdgeS005G003082F02LogY
  have hBridge38 : (q11EdgeS005G003082F02LogY ^ 2) = N3.frac (321614868804960304729) (1248683890656385987559001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1248683890656385987559001 - (321614868804960304729 : Int) * 1) * (1248683890656385987559001 : Int) = (1248362275787581027254272 : Int) * 1 * 1248683890656385987559001 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G003082F02LogY ^ 2)) = N3.frac (1248362275787581027254272) (1248683890656385987559001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4235857172224428652538565800678303385525604666164904251497024678405025196189489324489481697078155423405642998314095359078737597179495991184725912158424397749 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1248683890656385987559001 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4234766171804774489802693615367905372497815377701626261556398261487311037526829325313382058162774524247760361729522588500694853707553227479713099246865481728 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1248362275787581027254272 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (19846538531144278084202962880132383212674014632836076673264899628114865433773433023958388411499253227898662255005389177727178915575733 : Int) * 1248683890656385987559001 * (4234766171804774489802693615367905372497815377701626261556398261487311037526829325313382058162774524247760361729522588500694853707553227479713099246865481728 : Int) = (19846538531144278084202962880132383212674014632836076673264899628114865433773433023958388411499253227898662255005389177727178915575733 : Int) * 4235857172224428652538565800678303385525604666164904251497024678405025196189489324489481697078155423405642998314095359078737597179495991184725912158424397749 * (1248362275787581027254272 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogP6) / ((1 : Rat) - (q11EdgeS005G003082F02LogY ^ 2))) = N3.frac (19846538531144278084202962880132383212674014632836076673264899628114865433773433023958388411499253227898662255005389177727178915575733) (4234766171804774489802693615367905372497815377701626261556398261487311037526829325313382058162774524247760361729522588500694853707553227479713099246865481728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4234766171804774489802693615367905372497815377701626261556398261487311037526829325313382058162774524247760361729522588500694853707553227479713099246865481728 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2117383085902387244901346807683952686248907688850813130778199130743655518763414662656691029081387262123880180864761294250347426853776613739856549623432740864 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (19846538531144278084202962880132383212674014632836076673264899628114865433773433023958388411499253227898662255005389177727178915575733 : Int) * (2117383085902387244901346807683952686248907688850813130778199130743655518763414662656691029081387262123880180864761294250347426853776613739856549623432740864 : Int) = (19846538531144278084202962880132383212674014632836076673264899628114865433773433023958388411499253227898662255005389177727178915575733 : Int) * 1 * 4234766171804774489802693615367905372497815377701626261556398261487311037526829325313382058162774524247760361729522588500694853707553227479713099246865481728 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogP6) / ((1 : Rat) - (q11EdgeS005G003082F02LogY ^ 2)))) = N3.frac (19846538531144278084202962880132383212674014632836076673264899628114865433773433023958388411499253227898662255005389177727178915575733) (2117383085902387244901346807683952686248907688850813130778199130743655518763414662656691029081387262123880180864761294250347426853776613739856549623432740864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G003082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G003082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G003082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G003082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1135378875723 : Int) * 549755813888 - (567689437861 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G003082F02LogUp - q11EdgeS005G003082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1135378875722 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (567689437861 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1135378875722 : Int) = (1 : Int) * 1099511627776 * (567689437861 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G003082F02LogUp - q11EdgeS005G003082F02LogDown) / q11EdgeS005G003082F02LogDown) = N3.frac (1) (1135378875722) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2117383085902387244901346807683952686248907688850813130778199130743655518763414662656691029081387262123880180864761294250347426853776613739856549623432740864 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((13974534961116004114442322920378744804114807996653476117326438047142292064749100995035484623112199386697471378701669692775111954326504 : Int) * 2117383085902387244901346807683952686248907688850813130778199130743655518763414662656691029081387262123880180864761294250347426853776613739856549623432740864 - (19846538531144278084202962880132383212674014632836076673264899628114865433773433023958388411499253227898662255005389177727178915575733 : Int) * 435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455) * (116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520 : Int) = (3738274771528262150418421112678698323575554651462319363043553685060789063223612689873155175984109981702468741999228841036736189648523004035158943836096940061 : Int) * 435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455 * 2117383085902387244901346807683952686248907688850813130778199130743655518763414662656691029081387262123880180864761294250347426853776613739856549623432740864 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogP6) / ((1 : Rat) - (q11EdgeS005G003082F02LogY ^ 2))))) = N3.frac (3738274771528262150418421112678698323575554651462319363043553685060789063223612689873155175984109981702468741999228841036736189648523004035158943836096940061) (116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G003082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (11106116268599634024579436723958720945710174835853073329238982409563165047835140843021202716777448598557797426944911116005812499709864974564753554276352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((3738274771528262150418421112678698323575554651462319363043553685060789063223612689873155175984109981702468741999228841036736189648523004035158943836096940061 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520) * (11106116268599634024579436723958720945710174835853073329238982409563165047835140843021202716777448598557797426944911116005812499709864974564753554276352000000000000000000000 : Int) = (31149202377930700915136180562250208171327516902489705008596582533002307924254839125435256959223582556482117211891932518789062905912992299816249669416673921991507852181605261 : Int) * 116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogP6) / ((1 : Rat) - (q11EdgeS005G003082F02LogY ^ 2))))) + ((q11EdgeS005G003082F02LogK : Rat) * L2.lo)) = N3.frac (31149202377930700915136180562250208171327516902489705008596582533002307924254839125435256959223582556482117211891932518789062905912992299816249669416673921991507852181605261) (11106116268599634024579436723958720945710174835853073329238982409563165047835140843021202716777448598557797426944911116005812499709864974564753554276352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2117383085902387244901346807683952686248907688850813130778199130743655518763414662656691029081387262123880180864761294250347426853776613739856549623432740864 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((13974534961116004114442322920378744804114807996653476117326438047142292064749100995035484623112199386697471378701669692775111954326504 : Int) * 2117383085902387244901346807683952686248907688850813130778199130743655518763414662656691029081387262123880180864761294250347426853776613739856549623432740864 + (19846538531144278084202962880132383212674014632836076673264899628114865433773433023958388411499253227898662255005389177727178915575733 : Int) * 435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455) * (116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520 : Int) = (3738274771528262150420604231917124194164816977379133925196947826670401031657671828832247811181825059335104164724493758891805042496573596844708933516810270691 : Int) * 435339700065896953944890097782689346260956430865775221879201784516433400346003501353574533709081316374534595904792141119994453050699455 * 2117383085902387244901346807683952686248907688850813130778199130743655518763414662656691029081387262123880180864761294250347426853776613739856549623432740864 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogP6) / ((1 : Rat) - (q11EdgeS005G003082F02LogY ^ 2))))) = N3.frac (3738274771528262150420604231917124194164816977379133925196947826670401031657671828832247811181825059335104164724493758891805042496573596844708933516810270691) (116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1135378875722 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((3738274771528262150420604231917124194164816977379133925196947826670401031657671828832247811181825059335104164724493758891805042496573596844708933516810270691 : Int) * 1135378875722 + (1 : Int) * 116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520) * (116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520 : Int) = (3738274771630832378046669226409429811881345956969630533320342910208228615314792046197175452193853092522521060653175196695598840482668755019108654978754426851 : Int) * 116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520 * 1135378875722 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogP6) / ((1 : Rat) - (q11EdgeS005G003082F02LogY ^ 2))))) + ((q11EdgeS005G003082F02LogUp - q11EdgeS005G003082F02LogDown) / q11EdgeS005G003082F02LogDown)) = N3.frac (3738274771630832378046669226409429811881345956969630533320342910208228615314792046197175452193853092522521060653175196695598840482668755019108654978754426851) (116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G003082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (11106116268599634024579436723958720945710174835853073329238982409563165047835140843021202716777448598557797426944911116005812499709864974564753554276352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((3738274771630832378046669226409429811881345956969630533320342910208228615314792046197175452193853092522521060653175196695598840482668755019108654978754426851 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520) * (11106116268599634024579436723958720945710174835853073329238982409563165047835140843021202716777448598557797426944911116005812499709864974564753554276352000000000000000000000 : Int) = (31149202377940482774352305325036048843075114368309805865496945398135080221242599971104776811894032226949925396043758571771976523106633317321802547324473484618610555363554419 : Int) * 116456069724631298469574074422617397743689922886794722192800952190901053531987806446118006599476299416813409947561871183769108476957713755692110229288800747520 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogP6) / ((1 : Rat) - (q11EdgeS005G003082F02LogY ^ 2))))) + ((q11EdgeS005G003082F02LogUp - q11EdgeS005G003082F02LogDown) / q11EdgeS005G003082F02LogDown)) + ((q11EdgeS005G003082F02LogK : Rat) * L2.hi)) = N3.frac (31149202377940482774352305325036048843075114368309805865496945398135080221242599971104776811894032226949925396043758571771976523106633317321802547324473484618610555363554419) (11106116268599634024579436723958720945710174835853073329238982409563165047835140843021202716777448598557797426944911116005812499709864974564753554276352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (11106116268599634024579436723958720945710174835853073329238982409563165047835140843021202716777448598557797426944911116005812499709864974564753554276352000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3083788192215 : Int) * 11106116268599634024579436723958720945710174835853073329238982409563165047835140843021202716777448598557797426944911116005812499709864974564753554276352000000000000000000000 ≤ (31149202377930700915136180562250208171327516902489705008596582533002307924254839125435256959223582556482117211891932518789062905912992299816249669416673921991507852181605261 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (31149202377930700915136180562250208171327516902489705008596582533002307924254839125435256959223582556482117211891932518789062905912992299816249669416673921991507852181605261 : Int) * 1099511627776 < ((3083788192215 : Int)+1) * 11106116268599634024579436723958720945710174835853073329238982409563165047835140843021202716777448598557797426944911116005812499709864974564753554276352000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogP6) / ((1 : Rat) - (q11EdgeS005G003082F02LogY ^ 2))))) + ((q11EdgeS005G003082F02LogK : Rat) * L2.lo))) = N3.frac (3083788192215) 1099511627776 := root129_rdn_cert (3083788192215 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11106116268599634024579436723958720945710174835853073329238982409563165047835140843021202716777448598557797426944911116005812499709864974564753554276352000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3083788192217 : Int)-1) * 11106116268599634024579436723958720945710174835853073329238982409563165047835140843021202716777448598557797426944911116005812499709864974564753554276352000000000000000000000 < (31149202377940482774352305325036048843075114368309805865496945398135080221242599971104776811894032226949925396043758571771976523106633317321802547324473484618610555363554419 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (31149202377940482774352305325036048843075114368309805865496945398135080221242599971104776811894032226949925396043758571771976523106633317321802547324473484618610555363554419 : Int) * 1099511627776 ≤ (3083788192217 : Int) * 11106116268599634024579436723958720945710174835853073329238982409563165047835140843021202716777448598557797426944911116005812499709864974564753554276352000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogP6) / ((1 : Rat) - (q11EdgeS005G003082F02LogY ^ 2))))) + ((q11EdgeS005G003082F02LogUp - q11EdgeS005G003082F02LogDown) / q11EdgeS005G003082F02LogDown)) + ((q11EdgeS005G003082F02LogK : Rat) * L2.hi))) = N3.frac (3083788192217) 1099511627776 := root129_rup_cert (3083788192217 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G003082F02LogPositive.lo = N3.frac (3083788192215) (1099511627776) := by simp only [q11EdgeS005G003082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G003082F02LogPositive.hi = N3.frac (3083788192217) (1099511627776) := by simp only [q11EdgeS005G003082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3083788192215 : Int) * 1099511627776 = (3083788192215 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogP6) / ((1 : Rat) - (q11EdgeS005G003082F02LogY ^ 2))))) + ((q11EdgeS005G003082F02LogK : Rat) * L2.lo))) = q11EdgeS005G003082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3083788192217 : Int) * 1099511627776 = (3083788192217 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F02LogY * q11EdgeS005G003082F02LogP6) / ((1 : Rat) - (q11EdgeS005G003082F02LogY ^ 2))))) + ((q11EdgeS005G003082F02LogUp - q11EdgeS005G003082F02LogDown) / q11EdgeS005G003082F02LogDown)) + ((q11EdgeS005G003082F02LogK : Rat) * L2.hi))) = q11EdgeS005G003082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G003082F02LogValue : QI := ⟨((3083788192215 : Rat) / 1099511627776), ((3083788192217 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G003082F02LogValue_exact : logI q11EdgeS005G003082F02LogArgument = q11EdgeS005G003082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082F02LogArgument q11EdgeS005G003082F02LogK q11EdgeS005G003082F02LogPositive q11EdgeS005G003082F02LogValue q11EdgeS005G003082F02LogK_exact q11EdgeS005G003082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F02LogArgument = N3.frac (1111684164238912510490097513125575188087422201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 67285340335009982600929153190114580025000000 < (1111684164238912510490097513125575188087422201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082F02LogPositive.lo = N3.frac (3083788192215) (1099511627776) := by simp only [q11EdgeS005G003082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082F02LogPositive.hi = N3.frac (3083788192217) (1099511627776) := by simp only [q11EdgeS005G003082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082F02LogValue.lo = N3.frac (3083788192215) (1099511627776) := by simp only [q11EdgeS005G003082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082F02LogValue.hi = N3.frac (3083788192217) (1099511627776) := by simp only [q11EdgeS005G003082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3083788192215 : Int) * 1099511627776 = (3083788192215 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082F02LogPositive.lo = q11EdgeS005G003082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3083788192217 : Int) * 1099511627776 = (3083788192217 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082F02LogPositive.hi = q11EdgeS005G003082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082F02AtanMagnitude : Rat := ((32057855290548651300149 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082F02AtanReduced : Rat := ((9163955391050000000000 : Rat) / 32057855290548651300149)
def q11EdgeS005G003082F02AtanRatio : Rat := ((4597966273651348699851 : Rat) / 137395376553244605200596)
def q11EdgeS005G003082F02AtanDown : Rat := ((18397698339 : Rat) / 549755813888)
def q11EdgeS005G003082F02AtanUp : Rat := ((36795396679 : Rat) / 1099511627776)
def q11EdgeS005G003082F02AtanIndex : Nat := 1
theorem q11EdgeS005G003082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082F02AtanArgument = q11EdgeS005G003082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082F02AtanArgument = N3.frac (32057855290548651300149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9163955391050000000000 ≤ (32057855290548651300149 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082F02AtanMagnitude = N3.frac (32057855290548651300149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32057855290548651300149 : Int) * 9163955391050000000000 = (32057855290548651300149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082F02AtanArgument = q11EdgeS005G003082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082F02AtanMagnitude = q11EdgeS005G003082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G003082F02AtanMagnitude = N3.frac (32057855290548651300149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9163955391050000000000 < (32057855290548651300149 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G003082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (32057855290548651300149 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32057855290548651300149 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9163955391050000000000 * (32057855290548651300149 : Int) = (9163955391050000000000 : Int) * 1 * (32057855290548651300149 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G003082F02AtanMagnitude) = N3.frac (9163955391050000000000) (32057855290548651300149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G003082F02AtanReduced = N3.frac (9163955391050000000000) (32057855290548651300149) := by simp only [q11EdgeS005G003082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (32057855290548651300149 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (32057855290548651300149 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9163955391050000000000 : Int) * 32057855290548651300149 = (9163955391050000000000 : Int) * 32057855290548651300149 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G003082F02AtanMagnitude) = q11EdgeS005G003082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G003082F02AtanIndex_exact : atIdx q11EdgeS005G003082F02AtanReduced = q11EdgeS005G003082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G003082F02AtanReduced = N3.frac (9163955391050000000000) (32057855290548651300149) := by simp only [q11EdgeS005G003082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (32057855290548651300149 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 32057855290548651300149 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (32057855290548651300149 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9163955391050000000000 : Int) * 8 < (3 : Int) * 32057855290548651300149 := by decide +kernel
  have hBridge25 : q11EdgeS005G003082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G003082F02AtanIndex]
theorem q11EdgeS005G003082F02AtanRatio_exact : (q11EdgeS005G003082F02AtanReduced - (q11EdgeS005G003082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082F02AtanReduced * ((q11EdgeS005G003082F02AtanIndex : Rat) / 4)) = q11EdgeS005G003082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G003082F02AtanReduced = N3.frac (9163955391050000000000) (32057855290548651300149) := by simp only [q11EdgeS005G003082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G003082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G003082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32057855290548651300149 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (128231421162194605200596 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9163955391050000000000 : Int) * 4 - (1 : Int) * 32057855290548651300149) * (128231421162194605200596 : Int) = (4597966273651348699851 : Int) * 32057855290548651300149 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082F02AtanReduced - ((q11EdgeS005G003082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (4597966273651348699851) (128231421162194605200596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32057855290548651300149 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32057855290548651300149 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9163955391050000000000 : Int) * (1 : Int) * (32057855290548651300149 : Int) = (2290988847762500000000 : Int) * 32057855290548651300149 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082F02AtanReduced * ((q11EdgeS005G003082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2290988847762500000000) (32057855290548651300149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (32057855290548651300149 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32057855290548651300149 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 32057855290548651300149 + (2290988847762500000000 : Int) * 1) * (32057855290548651300149 : Int) = (34348844138311151300149 : Int) * 1 * 32057855290548651300149 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082F02AtanReduced * ((q11EdgeS005G003082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34348844138311151300149) (32057855290548651300149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (128231421162194605200596 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (32057855290548651300149 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (137395376553244605200596 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34348844138311151300149 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4597966273651348699851 : Int) * 32057855290548651300149 * (137395376553244605200596 : Int) = (4597966273651348699851 : Int) * 128231421162194605200596 * (34348844138311151300149 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082F02AtanReduced - ((q11EdgeS005G003082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082F02AtanReduced * ((q11EdgeS005G003082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4597966273651348699851) (137395376553244605200596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082F02AtanRatio = N3.frac (4597966273651348699851) (137395376553244605200596) := by simp only [q11EdgeS005G003082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (137395376553244605200596 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (137395376553244605200596 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4597966273651348699851 : Int) * 137395376553244605200596 = (4597966273651348699851 : Int) * 137395376553244605200596 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082F02AtanReduced - ((q11EdgeS005G003082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082F02AtanReduced * ((q11EdgeS005G003082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082F02AtanDown_exact : rdn q11EdgeS005G003082F02AtanRatio = q11EdgeS005G003082F02AtanDown := by
  have hBridge1 : q11EdgeS005G003082F02AtanRatio = N3.frac (4597966273651348699851) (137395376553244605200596) := by simp only [q11EdgeS005G003082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (137395376553244605200596 : Nat) := by decide +kernel
  have hInt3 : (36795396678 : Int) * 137395376553244605200596 ≤ (4597966273651348699851 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4597966273651348699851 : Int) * 1099511627776 < ((36795396678 : Int)+1) * 137395376553244605200596 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082F02AtanRatio) = N3.frac (36795396678) 1099511627776 := root129_rdn_cert (36795396678 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (36795396678 : Int) * 549755813888 = (18397698339 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082F02AtanRatio) = q11EdgeS005G003082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082F02AtanUp_exact : rup q11EdgeS005G003082F02AtanRatio = q11EdgeS005G003082F02AtanUp := by
  have hBridge1 : q11EdgeS005G003082F02AtanRatio = N3.frac (4597966273651348699851) (137395376553244605200596) := by simp only [q11EdgeS005G003082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (137395376553244605200596 : Nat) := by decide +kernel
  have hInt3 : ((36795396679 : Int)-1) * 137395376553244605200596 < (4597966273651348699851 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4597966273651348699851 : Int) * 1099511627776 ≤ (36795396679 : Int) * 137395376553244605200596 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082F02AtanRatio) = N3.frac (36795396679) 1099511627776 := root129_rup_cert (36795396679 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082F02AtanUp = N3.frac (36795396679) (1099511627776) := by simp only [q11EdgeS005G003082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (36795396679 : Int) * 1099511627776 = (36795396679 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082F02AtanRatio) = q11EdgeS005G003082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082F02AtanH0 : Rat := ((970503245211231324410363738186711347846598847239401896178761271641476572356423642351216658332178304596057108896201311653 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G003082F02AtanH1 : Rat := ((3210167449117865378949595188057632626103454997629516547005106714362605469001657205907157080428041 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G003082F02AtanH2 : Rat := ((2124038884546824137417977493937690274069826515285870651159878368008837013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G003082F02AtanH3 : Rat := ((1003907962397111838083196036550782351372548349111 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G003082F02AtanH4 : Rat := ((3321499726202674640211695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G003082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082F02AtanP1 : Rat := ((338475304172843358921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G003082F02AtanP2 : Rat := ((114565531534898832940208000691093630284241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G003082F02AtanP3 : Rat := ((38777603133998360375743779876458515798768591271499942413063961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G003082F02AtanP4 : Rat := ((13125261015873898940267203180043565145896938040846198175205730075451189050452946081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G003082F02AtanP5 : Rat := ((4442576714695880970170720830603298184894372970973291536865882739585663397460586542525747361100143338601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G003082F02AtanP6 : Rat := ((1503702504817879460558606834925095451704028208377653956716484611320891726294848451432883705596528971994949078202359877009521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G003082F02AtanH6_exact : hsum (-q11EdgeS005G003082F02AtanDown ^ 2) 6 0 = q11EdgeS005G003082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge8 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (-338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082F02AtanH5_exact : hsum (-q11EdgeS005G003082F02AtanDown ^ 2) 5 1 = q11EdgeS005G003082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge8 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (-338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-338475304172843358921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH6)) = q11EdgeS005G003082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F02AtanDown ^ 2) 5 0 q11EdgeS005G003082F02AtanH6 q11EdgeS005G003082F02AtanH5 q11EdgeS005G003082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3d1d34a70cf28d9d : q11EdgeS005G003082F02AtanH4 = N3.frac (3321499726202674640211695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanH4_exact : hsum (-q11EdgeS005G003082F02AtanDown ^ 2) 4 2 = q11EdgeS005G003082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge8 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (-338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F02AtanH4 = N3.frac (3321499726202674640211695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d1d34a70cf28d9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-338475304172843358921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-338475304172843358921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH5) = N3.frac (-338475304172843358921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-338475304172843358921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321499726202674640211695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH5)) = N3.frac (3321499726202674640211695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321499726202674640211695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321499726202674640211695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH5)) = q11EdgeS005G003082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F02AtanDown ^ 2) 4 1 q11EdgeS005G003082F02AtanH5 q11EdgeS005G003082F02AtanH4 q11EdgeS005G003082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_44bbe64692118d26 : q11EdgeS005G003082F02AtanH3 = N3.frac (1003907962397111838083196036550782351372548349111) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanH3_exact : hsum (-q11EdgeS005G003082F02AtanDown ^ 2) 3 3 = q11EdgeS005G003082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge8 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (-338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F02AtanH3 = N3.frac (1003907962397111838083196036550782351372548349111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_44bbe64692118d26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F02AtanH4 = N3.frac (3321499726202674640211695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d1d34a70cf28d9d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-338475304172843358921 : Int) * (3321499726202674640211695 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-124916181126274025976755134523174948700753455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH4) = N3.frac (-124916181126274025976755134523174948700753455) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-124916181126274025976755134523174948700753455 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003907962397111838083196036550782351372548349111 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH4)) = N3.frac (1003907962397111838083196036550782351372548349111) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003907962397111838083196036550782351372548349111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003907962397111838083196036550782351372548349111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH4)) = q11EdgeS005G003082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F02AtanDown ^ 2) 3 2 q11EdgeS005G003082F02AtanH4 q11EdgeS005G003082F02AtanH3 q11EdgeS005G003082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_09ff9b4241387e67 : q11EdgeS005G003082F02AtanH2 = N3.frac (2124038884546824137417977493937690274069826515285870651159878368008837013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanH2_exact : hsum (-q11EdgeS005G003082F02AtanDown ^ 2) 2 4 = q11EdgeS005G003082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge8 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (-338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F02AtanH2 = N3.frac (2124038884546824137417977493937690274069826515285870651159878368008837013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_09ff9b4241387e67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F02AtanH3 = N3.frac (1003907962397111838083196036550782351372548349111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_44bbe64692118d26
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-338475304172843358921 : Int) * (1003907962397111838083196036550782351372548349111 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-339798052933901822385462328726713057023009628521681566035818584269231 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH3) = N3.frac (-339798052933901822385462328726713057023009628521681566035818584269231) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-339798052933901822385462328726713057023009628521681566035818584269231 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124038884546824137417977493937690274069826515285870651159878368008837013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH3)) = N3.frac (2124038884546824137417977493937690274069826515285870651159878368008837013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124038884546824137417977493937690274069826515285870651159878368008837013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124038884546824137417977493937690274069826515285870651159878368008837013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH3)) = q11EdgeS005G003082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F02AtanDown ^ 2) 2 3 q11EdgeS005G003082F02AtanH3 q11EdgeS005G003082F02AtanH2 q11EdgeS005G003082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b278dc8e7a54dcba : q11EdgeS005G003082F02AtanH1 = N3.frac (3210167449117865378949595188057632626103454997629516547005106714362605469001657205907157080428041) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanH1_exact : hsum (-q11EdgeS005G003082F02AtanDown ^ 2) 1 5 = q11EdgeS005G003082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge8 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (-338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F02AtanH1 = N3.frac (3210167449117865378949595188057632626103454997629516547005106714362605469001657205907157080428041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b278dc8e7a54dcba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F02AtanH2 = N3.frac (2124038884546824137417977493937690274069826515285870651159878368008837013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_09ff9b4241387e67
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-338475304172843358921 : Int) * (2124038884546824137417977493937690274069826515285870651159878368008837013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-718934707521933217430974912140119582756200148639427599353776217093221824378082091937748542973 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH2) = N3.frac (-718934707521933217430974912140119582756200148639427599353776217093221824378082091937748542973) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-718934707521933217430974912140119582756200148639427599353776217093221824378082091937748542973 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210167449117865378949595188057632626103454997629516547005106714362605469001657205907157080428041 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH2)) = N3.frac (3210167449117865378949595188057632626103454997629516547005106714362605469001657205907157080428041) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210167449117865378949595188057632626103454997629516547005106714362605469001657205907157080428041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210167449117865378949595188057632626103454997629516547005106714362605469001657205907157080428041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH2)) = q11EdgeS005G003082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F02AtanDown ^ 2) 1 4 q11EdgeS005G003082F02AtanH2 q11EdgeS005G003082F02AtanH1 q11EdgeS005G003082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54c79789b0e45105 : q11EdgeS005G003082F02AtanH0 = N3.frac (970503245211231324410363738186711347846598847239401896178761271641476572356423642351216658332178304596057108896201311653) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanH0_exact : hsum (-q11EdgeS005G003082F02AtanDown ^ 2) 0 6 = q11EdgeS005G003082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge8 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (-338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F02AtanH0 = N3.frac (970503245211231324410363738186711347846598847239401896178761271641476572356423642351216658332178304596057108896201311653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_54c79789b0e45105
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F02AtanH1 = N3.frac (3210167449117865378949595188057632626103454997629516547005106714362605469001657205907157080428041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b278dc8e7a54dcba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-338475304172843358921 : Int) * (3210167449117865378949595188057632626103454997629516547005106714362605469001657205907157080428041 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-362187467928643380191809880827296310565928384866709719484677839138012093267627114030862188186016793418204784958634587 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH1) = N3.frac (-362187467928643380191809880827296310565928384866709719484677839138012093267627114030862188186016793418204784958634587) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-362187467928643380191809880827296310565928384866709719484677839138012093267627114030862188186016793418204784958634587 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970503245211231324410363738186711347846598847239401896178761271641476572356423642351216658332178304596057108896201311653 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH1)) = N3.frac (970503245211231324410363738186711347846598847239401896178761271641476572356423642351216658332178304596057108896201311653) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970503245211231324410363738186711347846598847239401896178761271641476572356423642351216658332178304596057108896201311653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970503245211231324410363738186711347846598847239401896178761271641476572356423642351216658332178304596057108896201311653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082F02AtanDown ^ 2)) * q11EdgeS005G003082F02AtanH1)) = q11EdgeS005G003082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F02AtanDown ^ 2) 0 5 q11EdgeS005G003082F02AtanH1 q11EdgeS005G003082F02AtanH0 q11EdgeS005G003082F02AtanH1_exact hBridge33
theorem q11EdgeS005G003082F02AtanP0_exact : (q11EdgeS005G003082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G003082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ddeeaad758a9e643 : q11EdgeS005G003082F02AtanP1 = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanP1_exact : (q11EdgeS005G003082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G003082F02AtanP1 = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ddeeaad758a9e643
  have hBridge2 : q11EdgeS005G003082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge10 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (338475304172843358921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F02AtanP0 * (q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (338475304172843358921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (338475304172843358921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F02AtanP0 * (q11EdgeS005G003082F02AtanDown ^ 2)) = q11EdgeS005G003082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F02AtanDown ^ 2) 0 q11EdgeS005G003082F02AtanP0 q11EdgeS005G003082F02AtanP1 q11EdgeS005G003082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a2f26adf8c66c59b : q11EdgeS005G003082F02AtanP2 = N3.frac (114565531534898832940208000691093630284241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanP2_exact : (q11EdgeS005G003082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G003082F02AtanP2 = N3.frac (114565531534898832940208000691093630284241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a2f26adf8c66c59b
  have hBridge2 : q11EdgeS005G003082F02AtanP1 = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ddeeaad758a9e643
  have hBridge3 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge10 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (338475304172843358921 : Int) * (338475304172843358921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (114565531534898832940208000691093630284241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F02AtanP1 * (q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (114565531534898832940208000691093630284241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114565531534898832940208000691093630284241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (114565531534898832940208000691093630284241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F02AtanP1 * (q11EdgeS005G003082F02AtanDown ^ 2)) = q11EdgeS005G003082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F02AtanDown ^ 2) 1 q11EdgeS005G003082F02AtanP1 q11EdgeS005G003082F02AtanP2 q11EdgeS005G003082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_799de245ff012025 : q11EdgeS005G003082F02AtanP3 = N3.frac (38777603133998360375743779876458515798768591271499942413063961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanP3_exact : (q11EdgeS005G003082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G003082F02AtanP3 = N3.frac (38777603133998360375743779876458515798768591271499942413063961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_799de245ff012025
  have hBridge2 : q11EdgeS005G003082F02AtanP2 = N3.frac (114565531534898832940208000691093630284241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a2f26adf8c66c59b
  have hBridge3 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge10 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114565531534898832940208000691093630284241 : Int) * (338475304172843358921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (38777603133998360375743779876458515798768591271499942413063961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F02AtanP2 * (q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (38777603133998360375743779876458515798768591271499942413063961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38777603133998360375743779876458515798768591271499942413063961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (38777603133998360375743779876458515798768591271499942413063961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F02AtanP2 * (q11EdgeS005G003082F02AtanDown ^ 2)) = q11EdgeS005G003082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F02AtanDown ^ 2) 2 q11EdgeS005G003082F02AtanP2 q11EdgeS005G003082F02AtanP3 q11EdgeS005G003082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fd4138330f117a2a : q11EdgeS005G003082F02AtanP4 = N3.frac (13125261015873898940267203180043565145896938040846198175205730075451189050452946081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanP4_exact : (q11EdgeS005G003082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G003082F02AtanP4 = N3.frac (13125261015873898940267203180043565145896938040846198175205730075451189050452946081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fd4138330f117a2a
  have hBridge2 : q11EdgeS005G003082F02AtanP3 = N3.frac (38777603133998360375743779876458515798768591271499942413063961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_799de245ff012025
  have hBridge3 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge10 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38777603133998360375743779876458515798768591271499942413063961 : Int) * (338475304172843358921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13125261015873898940267203180043565145896938040846198175205730075451189050452946081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F02AtanP3 * (q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (13125261015873898940267203180043565145896938040846198175205730075451189050452946081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13125261015873898940267203180043565145896938040846198175205730075451189050452946081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13125261015873898940267203180043565145896938040846198175205730075451189050452946081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F02AtanP3 * (q11EdgeS005G003082F02AtanDown ^ 2)) = q11EdgeS005G003082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F02AtanDown ^ 2) 3 q11EdgeS005G003082F02AtanP3 q11EdgeS005G003082F02AtanP4 q11EdgeS005G003082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_816697921e4d1e6e : q11EdgeS005G003082F02AtanP5 = N3.frac (4442576714695880970170720830603298184894372970973291536865882739585663397460586542525747361100143338601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanP5_exact : (q11EdgeS005G003082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G003082F02AtanP5 = N3.frac (4442576714695880970170720830603298184894372970973291536865882739585663397460586542525747361100143338601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_816697921e4d1e6e
  have hBridge2 : q11EdgeS005G003082F02AtanP4 = N3.frac (13125261015873898940267203180043565145896938040846198175205730075451189050452946081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fd4138330f117a2a
  have hBridge3 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge10 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13125261015873898940267203180043565145896938040846198175205730075451189050452946081 : Int) * (338475304172843358921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4442576714695880970170720830603298184894372970973291536865882739585663397460586542525747361100143338601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F02AtanP4 * (q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (4442576714695880970170720830603298184894372970973291536865882739585663397460586542525747361100143338601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4442576714695880970170720830603298184894372970973291536865882739585663397460586542525747361100143338601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4442576714695880970170720830603298184894372970973291536865882739585663397460586542525747361100143338601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F02AtanP4 * (q11EdgeS005G003082F02AtanDown ^ 2)) = q11EdgeS005G003082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F02AtanDown ^ 2) 4 q11EdgeS005G003082F02AtanP4 q11EdgeS005G003082F02AtanP5 q11EdgeS005G003082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a9ade251cd958b3f : q11EdgeS005G003082F02AtanP6 = N3.frac (1503702504817879460558606834925095451704028208377653956716484611320891726294848451432883705596528971994949078202359877009521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanP6_exact : (q11EdgeS005G003082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G003082F02AtanP6 = N3.frac (1503702504817879460558606834925095451704028208377653956716484611320891726294848451432883705596528971994949078202359877009521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a9ade251cd958b3f
  have hBridge2 : q11EdgeS005G003082F02AtanP5 = N3.frac (4442576714695880970170720830603298184894372970973291536865882739585663397460586542525747361100143338601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_816697921e4d1e6e
  have hBridge3 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18397698339 : Int) * (18397698339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338475304172843358921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F02AtanDown ^ 2) = (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanDown) := pow_two q11EdgeS005G003082F02AtanDown
  have hBridge10 : (q11EdgeS005G003082F02AtanDown ^ 2) = N3.frac (338475304172843358921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4442576714695880970170720830603298184894372970973291536865882739585663397460586542525747361100143338601 : Int) * (338475304172843358921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1503702504817879460558606834925095451704028208377653956716484611320891726294848451432883705596528971994949078202359877009521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F02AtanP5 * (q11EdgeS005G003082F02AtanDown ^ 2)) = N3.frac (1503702504817879460558606834925095451704028208377653956716484611320891726294848451432883705596528971994949078202359877009521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1503702504817879460558606834925095451704028208377653956716484611320891726294848451432883705596528971994949078202359877009521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1503702504817879460558606834925095451704028208377653956716484611320891726294848451432883705596528971994949078202359877009521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F02AtanP5 * (q11EdgeS005G003082F02AtanDown ^ 2)) = q11EdgeS005G003082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F02AtanDown ^ 2) 5 q11EdgeS005G003082F02AtanP5 q11EdgeS005G003082F02AtanP6 q11EdgeS005G003082F02AtanP5_exact hBridge19
def q11EdgeS005G003082F02AtanSeries : QI := ⟨((70152556082949186432830204656041522037799190666408498303333267235294945409272941434741338741725651247430468501826136671950571024991740447306523447789796109 : Rat) / (5005 * 2 ^ 507)), ((70152556084856455923654889966863594205898469877423760273050364410731806151514504642494177917519239229652824726224783657517117137656823288002430134660187379 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G003082F02AtanShifted : QI := ⟨((55683968185366976484965857286234050270326413164663509902766091450767400522931979160211114991598365870884259736722795993152844319137026700759237546595517229009460737649533 : Rat) / (477313995361328125 * 2 ^ 507)), ((55683968185548867878152313511525039270962492848517281895589619387339563036255831200680003606868119269388821402095070531578369431604224405883005072586718945090256862663811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G003082F02AtanPositive : QI := ⟨((258462258193309868693746675039166671570636802045307676843122706006983043764209414738564326195918981309586287457467824086615928738151256488853102945786422115883659691862909 : Rat) / (477313995361328125 * 2 ^ 507)), ((258462258193491760087933089760094879202829034953808795867003624900613649836576471936340413886567482031527785573773396373243369613195263163422740367347213455513766686053507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G003082F02AtanValue : QI := ⟨((1420970267589 : Rat) / 1099511627776), ((1420970267591 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a765c3d0404f20fe : q11EdgeS005G003082F02AtanSeries.lo = N3.frac (70152556082949186432830204656041522037799190666408498303333267235294945409272941434741338741725651247430468501826136671950571024991740447306523447789796109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ad82b34cf147fdc : q11EdgeS005G003082F02AtanSeries.hi = N3.frac (70152556084856455923654889966863594205898469877423760273050364410731806151514504642494177917519239229652824726224783657517117137656823288002430134660187379) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanSeries_exact : atser q11EdgeS005G003082F02AtanRatio = q11EdgeS005G003082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082F02AtanRatio q11EdgeS005G003082F02AtanDown q11EdgeS005G003082F02AtanUp q11EdgeS005G003082F02AtanH0 q11EdgeS005G003082F02AtanP6 q11EdgeS005G003082F02AtanSeries
    q11EdgeS005G003082F02AtanDown_exact q11EdgeS005G003082F02AtanUp_exact q11EdgeS005G003082F02AtanH0_exact q11EdgeS005G003082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F02AtanDown = N3.frac (18397698339) (549755813888) := by simp only [q11EdgeS005G003082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082F02AtanUp = N3.frac (36795396679) (1099511627776) := by simp only [q11EdgeS005G003082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082F02AtanH0 = N3.frac (970503245211231324410363738186711347846598847239401896178761271641476572356423642351216658332178304596057108896201311653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_54c79789b0e45105
  have hBridge7 : q11EdgeS005G003082F02AtanP6 = N3.frac (1503702504817879460558606834925095451704028208377653956716484611320891726294848451432883705596528971994949078202359877009521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a9ade251cd958b3f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (18397698339 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G003082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (18397698339 : Int) * (970503245211231324410363738186711347846598847239401896178761271641476572356423642351216658332178304596057108896201311653 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (17855025942416780241249319100423490236149822838655659000681446694355921338749188560865308769627047304718715938288784994808019444367 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanH0) = N3.frac (17855025942416780241249319100423490236149822838655659000681446694355921338749188560865308769627047304718715938288784994808019444367) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18397698339 : Int) * (1503702504817879460558606834925095451704028208377653956716484611320891726294848451432883705596528971994949078202359877009521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (27664665075238040449021296979055475781231654488878710084199646827617430308853575979183486720433426072236852172433137415138308788885619 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanP6) = N3.frac (27664665075238040449021296979055475781231654488878710084199646827617430308853575979183486720433426072236852172433137415138308788885619) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (27664665075238040449021296979055475781231654488878710084199646827617430308853575979183486720433426072236852172433137415138308788885619 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (27664665075238040449021296979055475781231654488878710084199646827617430308853575979183486720433426072236852172433137415138308788885619 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanP6) / (13 : Rat)) = N3.frac (27664665075238040449021296979055475781231654488878710084199646827617430308853575979183486720433426072236852172433137415138308788885619) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((17855025942416780241249319100423490236149822838655659000681446694355921338749188560865308769627047304718715938288784994808019444367 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (27664665075238040449021296979055475781231654488878710084199646827617430308853575979183486720433426072236852172433137415138308788885619 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (70152556082949186432830204656041522037799190666408498303333267235294945409272941434741338741725651247430468501826136671950571024991740447306523447789796109 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanH0) - ((q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanP6) / (13 : Rat))) = N3.frac (70152556082949186432830204656041522037799190666408498303333267235294945409272941434741338741725651247430468501826136671950571024991740447306523447789796109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((17855025942416780241249319100423490236149822838655659000681446694355921338749188560865308769627047304718715938288784994808019444367 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (27664665075238040449021296979055475781231654488878710084199646827617430308853575979183486720433426072236852172433137415138308788885619 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (70152556082949186454131996763974813183545589340281214654881641191731552174106669492006760079542904751401753276559874747572947197765256256963021215231722739 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanH0) + ((q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanP6) / (13 : Rat))) = N3.frac (70152556082949186454131996763974813183545589340281214654881641191731552174106669492006760079542904751401753276559874747572947197765256256963021215231722739) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((36795396679 : Int) * 549755813888 - (18397698339 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G003082F02AtanUp - q11EdgeS005G003082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((70152556082949186454131996763974813183545589340281214654881641191731552174106669492006760079542904751401753276559874747572947197765256256963021215231722739 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (70152556084856455923654889966863594205898469877423760273050364410731806151514504642494177917519239229652824726224783657517117137656823288002430134660187379 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanH0) + ((q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G003082F02AtanUp - q11EdgeS005G003082F02AtanDown)) = N3.frac (70152556084856455923654889966863594205898469877423760273050364410731806151514504642494177917519239229652824726224783657517117137656823288002430134660187379) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G003082F02AtanSeries.lo = N3.frac (70152556082949186432830204656041522037799190666408498303333267235294945409272941434741338741725651247430468501826136671950571024991740447306523447789796109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a765c3d0404f20fe
  have hBridge52 : q11EdgeS005G003082F02AtanSeries.hi = N3.frac (70152556084856455923654889966863594205898469877423760273050364410731806151514504642494177917519239229652824726224783657517117137656823288002430134660187379) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ad82b34cf147fdc
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (70152556082949186432830204656041522037799190666408498303333267235294945409272941434741338741725651247430468501826136671950571024991740447306523447789796109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (70152556082949186432830204656041522037799190666408498303333267235294945409272941434741338741725651247430468501826136671950571024991740447306523447789796109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanH0) - ((q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanP6) / (13 : Rat))) = q11EdgeS005G003082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (70152556084856455923654889966863594205898469877423760273050364410731806151514504642494177917519239229652824726224783657517117137656823288002430134660187379 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (70152556084856455923654889966863594205898469877423760273050364410731806151514504642494177917519239229652824726224783657517117137656823288002430134660187379 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanH0) + ((q11EdgeS005G003082F02AtanDown * q11EdgeS005G003082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G003082F02AtanUp - q11EdgeS005G003082F02AtanDown)) = q11EdgeS005G003082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_564b7d914ec64948 : q11EdgeS005G003082F02AtanShifted.lo = N3.frac (55683968185366976484965857286234050270326413164663509902766091450767400522931979160211114991598365870884259736722795993152844319137026700759237546595517229009460737649533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bee73429e1527d18 : q11EdgeS005G003082F02AtanShifted.hi = N3.frac (55683968185548867878152313511525039270962492848517281895589619387339563036255831200680003606868119269388821402095070531578369431604224405883005072586718945090256862663811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanShifted_exact : atanS q11EdgeS005G003082F02AtanReduced = q11EdgeS005G003082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082F02AtanReduced q11EdgeS005G003082F02AtanRatio q11EdgeS005G003082F02AtanIndex q11EdgeS005G003082F02AtanSeries q11EdgeS005G003082F02AtanShifted
    q11EdgeS005G003082F02AtanIndex_exact q11EdgeS005G003082F02AtanRatio_exact q11EdgeS005G003082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082F02AtanSeries.lo = N3.frac (70152556082949186432830204656041522037799190666408498303333267235294945409272941434741338741725651247430468501826136671950571024991740447306523447789796109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a765c3d0404f20fe
  have hBridge9 : q11EdgeS005G003082F02AtanSeries.hi = N3.frac (70152556084856455923654889966863594205898469877423760273050364410731806151514504642494177917519239229652824726224783657517117137656823288002430134660187379) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ad82b34cf147fdc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (70152556082949186432830204656041522037799190666408498303333267235294945409272941434741338741725651247430468501826136671950571024991740447306523447789796109 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (55683968185366976484965857286234050270326413164663509902766091450767400522931979160211114991598365870884259736722795993152844319137026700759237546595517229009460737649533 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G003082F02AtanSeries.lo) = N3.frac (55683968185366976484965857286234050270326413164663509902766091450767400522931979160211114991598365870884259736722795993152844319137026700759237546595517229009460737649533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (70152556084856455923654889966863594205898469877423760273050364410731806151514504642494177917519239229652824726224783657517117137656823288002430134660187379 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (55683968185548867878152313511525039270962492848517281895589619387339563036255831200680003606868119269388821402095070531578369431604224405883005072586718945090256862663811 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G003082F02AtanSeries.hi) = N3.frac (55683968185548867878152313511525039270962492848517281895589619387339563036255831200680003606868119269388821402095070531578369431604224405883005072586718945090256862663811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082F02AtanShifted.lo = N3.frac (55683968185366976484965857286234050270326413164663509902766091450767400522931979160211114991598365870884259736722795993152844319137026700759237546595517229009460737649533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_564b7d914ec64948
  have hBridge21 : q11EdgeS005G003082F02AtanShifted.hi = N3.frac (55683968185548867878152313511525039270962492848517281895589619387339563036255831200680003606868119269388821402095070531578369431604224405883005072586718945090256862663811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bee73429e1527d18
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (55683968185366976484965857286234050270326413164663509902766091450767400522931979160211114991598365870884259736722795993152844319137026700759237546595517229009460737649533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (55683968185366976484965857286234050270326413164663509902766091450767400522931979160211114991598365870884259736722795993152844319137026700759237546595517229009460737649533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G003082F02AtanSeries.lo) = q11EdgeS005G003082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (55683968185548867878152313511525039270962492848517281895589619387339563036255831200680003606868119269388821402095070531578369431604224405883005072586718945090256862663811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (55683968185548867878152313511525039270962492848517281895589619387339563036255831200680003606868119269388821402095070531578369431604224405883005072586718945090256862663811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G003082F02AtanSeries.hi) = q11EdgeS005G003082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_453ff8a48bbe5ed3 : q11EdgeS005G003082F02AtanPositive.lo = N3.frac (258462258193309868693746675039166671570636802045307676843122706006983043764209414738564326195918981309586287457467824086615928738151256488853102945786422115883659691862909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2820ce356cda71cc : q11EdgeS005G003082F02AtanPositive.hi = N3.frac (258462258193491760087933089760094879202829034953808795867003624900613649836576471936340413886567482031527785573773396373243369613195263163422740367347213455513766686053507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F02AtanPositive_exact : atanP q11EdgeS005G003082F02AtanMagnitude = q11EdgeS005G003082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082F02AtanMagnitude q11EdgeS005G003082F02AtanReduced q11EdgeS005G003082F02AtanShifted q11EdgeS005G003082F02AtanPositive
    q11EdgeS005G003082F02AtanReduced_exact q11EdgeS005G003082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F02AtanMagnitude = N3.frac (32057855290548651300149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9163955391050000000000 < (32057855290548651300149 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G003082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G003082F02AtanShifted.lo = N3.frac (55683968185366976484965857286234050270326413164663509902766091450767400522931979160211114991598365870884259736722795993152844319137026700759237546595517229009460737649533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_564b7d914ec64948
  have hBridge24 : q11EdgeS005G003082F02AtanShifted.hi = N3.frac (55683968185548867878152313511525039270962492848517281895589619387339563036255831200680003606868119269388821402095070531578369431604224405883005072586718945090256862663811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bee73429e1527d18
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (55683968185548867878152313511525039270962492848517281895589619387339563036255831200680003606868119269388821402095070531578369431604224405883005072586718945090256862663811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (258462258193309868693746675039166671570636802045307676843122706006983043764209414738564326195918981309586287457467824086615928738151256488853102945786422115883659691862909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082F02AtanShifted.hi) = N3.frac (258462258193309868693746675039166671570636802045307676843122706006983043764209414738564326195918981309586287457467824086615928738151256488853102945786422115883659691862909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (55683968185366976484965857286234050270326413164663509902766091450767400522931979160211114991598365870884259736722795993152844319137026700759237546595517229009460737649533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (258462258193491760087933089760094879202829034953808795867003624900613649836576471936340413886567482031527785573773396373243369613195263163422740367347213455513766686053507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082F02AtanShifted.lo) = N3.frac (258462258193491760087933089760094879202829034953808795867003624900613649836576471936340413886567482031527785573773396373243369613195263163422740367347213455513766686053507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G003082F02AtanPositive.lo = N3.frac (258462258193309868693746675039166671570636802045307676843122706006983043764209414738564326195918981309586287457467824086615928738151256488853102945786422115883659691862909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_453ff8a48bbe5ed3
  have hBridge46 : q11EdgeS005G003082F02AtanPositive.hi = N3.frac (258462258193491760087933089760094879202829034953808795867003624900613649836576471936340413886567482031527785573773396373243369613195263163422740367347213455513766686053507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2820ce356cda71cc
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (258462258193309868693746675039166671570636802045307676843122706006983043764209414738564326195918981309586287457467824086615928738151256488853102945786422115883659691862909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (258462258193309868693746675039166671570636802045307676843122706006983043764209414738564326195918981309586287457467824086615928738151256488853102945786422115883659691862909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082F02AtanShifted.hi) = q11EdgeS005G003082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (258462258193491760087933089760094879202829034953808795867003624900613649836576471936340413886567482031527785573773396373243369613195263163422740367347213455513766686053507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (258462258193491760087933089760094879202829034953808795867003624900613649836576471936340413886567482031527785573773396373243369613195263163422740367347213455513766686053507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082F02AtanShifted.lo) = q11EdgeS005G003082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G003082F02AtanValue_exact : atanI q11EdgeS005G003082F02AtanArgument = q11EdgeS005G003082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082F02AtanArgument q11EdgeS005G003082F02AtanMagnitude q11EdgeS005G003082F02AtanPositive q11EdgeS005G003082F02AtanValue
    q11EdgeS005G003082F02AtanMagnitude_exact q11EdgeS005G003082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F02AtanArgument = N3.frac (32057855290548651300149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9163955391050000000000 ≤ (32057855290548651300149 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082F02AtanPositive.lo = N3.frac (258462258193309868693746675039166671570636802045307676843122706006983043764209414738564326195918981309586287457467824086615928738151256488853102945786422115883659691862909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_453ff8a48bbe5ed3
  have hBridge10 : q11EdgeS005G003082F02AtanPositive.hi = N3.frac (258462258193491760087933089760094879202829034953808795867003624900613649836576471936340413886567482031527785573773396373243369613195263163422740367347213455513766686053507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2820ce356cda71cc
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1420970267589 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (258462258193309868693746675039166671570636802045307676843122706006983043764209414738564326195918981309586287457467824086615928738151256488853102945786422115883659691862909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 84437010617540083176667437085748408222259387435476834436717908610546787382923807144303017381462165248052932773286110534855105802149277265809176615792772440225656428560384 rfl
  have hInt13 : (258462258193309868693746675039166671570636802045307676843122706006983043764209414738564326195918981309586287457467824086615928738151256488853102945786422115883659691862909 : Int) * 1099511627776 < ((1420970267589 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 115554688509903643134563207843720997989218803976211877371923122850893027692825657543084272805197384392330219742075683354318873311768647444052997219471227559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS005G003082F02AtanPositive.lo) = N3.frac (1420970267589) 1099511627776 := root129_rdn_cert (1420970267589 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1420970267591 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (258462258193491760087933089760094879202829034953808795867003624900613649836576471936340413886567482031527785573773396373243369613195263163422740367347213455513766686053507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 84437014390447269858619139462067706580961442288617472150497558230840085192857686370765489030610368510847332546896270434514721077302098202376207155911371359772639003410431 rfl
  have hInt17 : (258462258193491760087933089760094879202829034953808795867003624900613649836576471936340413886567482031527785573773396373243369613195263163422740367347213455513766686053507 : Int) * 1099511627776 ≤ (1420970267591 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115554684736996456452611505467401699630516749123071239658143473230599729882891778316621801156049181129535819968465523454659258036615826507485966679352628640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS005G003082F02AtanPositive.hi) = N3.frac (1420970267591) 1099511627776 := root129_rup_cert (1420970267591 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082F02AtanValue.lo = N3.frac (1420970267589) (1099511627776) := by simp only [q11EdgeS005G003082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082F02AtanValue.hi = N3.frac (1420970267591) (1099511627776) := by simp only [q11EdgeS005G003082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1420970267589 : Int) * 1099511627776 = (1420970267589 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082F02AtanPositive.lo) = q11EdgeS005G003082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1420970267591 : Int) * 1099511627776 = (1420970267591 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082F02AtanPositive.hi) = q11EdgeS005G003082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082F02 : EV := ⟨⟨((3316387094803 : Rat) / 1099511627776), ((1658193547405 : Rat) / 549755813888)⟩, ⟨((3083788192215 : Rat) / 2199023255552), ((3083788192217 : Rat) / 2199023255552)⟩, ⟨((1420970267589 : Rat) / 1099511627776), ((1420970267591 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G003082F02AtU_exact : edge q11EdgeS005G003082F02U q11EdgeS005G003082Y = q11EdgeS005G003082F02 := by
  refine q11Edge082_exact q11EdgeS005G003082F02U q11EdgeS005G003082Y q11EdgeS005G003082F02LogArgument q11EdgeS005G003082F02AtanArgument q11EdgeS005G003082F02LogValue q11EdgeS005G003082F02AtanValue q11EdgeS005G003082F02
    q11EdgeS005G003082F02LogArgument_exact q11EdgeS005G003082F02AtanArgument_exact q11EdgeS005G003082F02LogValue_exact q11EdgeS005G003082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F02U = N3.frac (32057855290548651300149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 8202764188675058005000 ≤ (32057855290548651300149 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082F02LogValue.lo = N3.frac (3083788192215) (1099511627776) := by simp only [q11EdgeS005G003082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082F02LogValue.hi = N3.frac (3083788192217) (1099511627776) := by simp only [q11EdgeS005G003082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3083788192215 : Int) * (2199023255552 : Int) = (3083788192215 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.lo) = N3.frac (3083788192215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3083788192217 : Int) * (2199023255552 : Int) = (3083788192217 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.hi) = N3.frac (3083788192217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082F02AtanValue.lo = N3.frac (1420970267589) (1099511627776) := by simp only [q11EdgeS005G003082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082F02AtanValue.hi = N3.frac (1420970267591) (1099511627776) := by simp only [q11EdgeS005G003082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3083788192215 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (884764936663 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.lo) - (1 : Rat)) = N3.frac (884764936663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (32057855290548651300149 : Int) * (884764936663 : Int) * (18038069210705586023617538293760000 : Int) = (28363666305693896930096402587462787 : Int) * 8202764188675058005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.lo) - (1 : Rat))) = N3.frac (28363666305693896930096402587462787) (18038069210705586023617538293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (1420970267589 : Int) * (14092241570863739080951201792 : Int) = (20346418975303090055747578125 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082F02AtanValue.lo) = N3.frac (20346418975303090055747578125) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((28363666305693896930096402587462787 : Int) * 14092241570863739080951201792 + (20346418975303090055747578125 : Int) * 18038069210705586023617538293760000) * (18038069210705586023617538293760000 : Int) = (54407082594081852201453302587462787 : Int) * 18038069210705586023617538293760000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F02AtanValue.lo)) = N3.frac (54407082594081852201453302587462787) (18038069210705586023617538293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3083788192217 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (884764936665 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.hi) - (1 : Rat)) = N3.frac (884764936665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3607613842141117204723507658752000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (32057855290548651300149 : Int) * (884764936665 : Int) * (3607613842141117204723507658752000 : Int) = (5672733261151602528135499978012617 : Int) * 8202764188675058005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.hi) - (1 : Rat))) = N3.frac (5672733261151602528135499978012617) (3607613842141117204723507658752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (1420970267591 : Int) * (14092241570863739080951201792 : Int) = (20346418975331727416344609375 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082F02AtanValue.hi) = N3.frac (20346418975331727416344609375) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3607613842141117204723507658752000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3607613842141117204723507658752000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((5672733261151602528135499978012617 : Int) * 14092241570863739080951201792 + (20346418975331727416344609375 : Int) * 3607613842141117204723507658752000) * (3607613842141117204723507658752000 : Int) = (10881416518836524746719719978012617 : Int) * 3607613842141117204723507658752000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F02AtanValue.hi)) = N3.frac (10881416518836524746719719978012617) (3607613842141117204723507658752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18038069210705586023617538293760000 : Nat) := by decide +kernel
  have hInt79 : (3316387094803 : Int) * 18038069210705586023617538293760000 ≤ (54407082594081852201453302587462787 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (54407082594081852201453302587462787 : Int) * 1099511627776 < ((3316387094803 : Int)+1) * 18038069210705586023617538293760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F02AtanValue.lo))) = N3.frac (3316387094803) 1099511627776 := root129_rdn_cert (3316387094803 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3607613842141117204723507658752000 : Nat) := by decide +kernel
  have hInt83 : ((3316387094810 : Int)-1) * 3607613842141117204723507658752000 < (10881416518836524746719719978012617 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10881416518836524746719719978012617 : Int) * 1099511627776 ≤ (3316387094810 : Int) * 3607613842141117204723507658752000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F02AtanValue.hi))) = N3.frac (3316387094810) 1099511627776 := root129_rup_cert (3316387094810 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082F02.g.lo = N3.frac (3316387094803) (1099511627776) := by simp only [q11EdgeS005G003082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3316387094803 : Int) * 1099511627776 = (3316387094803 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F02AtanValue.lo))) = q11EdgeS005G003082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082F02.g.hi = N3.frac (1658193547405) (549755813888) := by simp only [q11EdgeS005G003082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3316387094810 : Int) * 549755813888 = (1658193547405 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F02AtanValue.hi))) = q11EdgeS005G003082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082F02.l.lo = N3.frac (3083788192215) (2199023255552) := by simp only [q11EdgeS005G003082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3083788192215 : Int) * 2199023255552 = (3083788192215 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.lo) = q11EdgeS005G003082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082F02.l.hi = N3.frac (3083788192217) (2199023255552) := by simp only [q11EdgeS005G003082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3083788192217 : Int) * 2199023255552 = (3083788192217 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F02LogValue.hi) = q11EdgeS005G003082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082F02.a.lo = N3.frac (1420970267589) (1099511627776) := by simp only [q11EdgeS005G003082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1420970267589 : Int) * 1099511627776 = (1420970267589 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082F02AtanValue.lo = q11EdgeS005G003082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082F02.a.hi = N3.frac (1420970267591) (1099511627776) := by simp only [q11EdgeS005G003082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1420970267591 : Int) * 1099511627776 = (1420970267591 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082F02AtanValue.hi = q11EdgeS005G003082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082F02_exact : edge (q11EdgeS005G003082X + frequencyEdge 2) q11EdgeS005G003082Y = q11EdgeS005G003082F02 := by
  rw [q11EdgeS005G003082F02U_exact]
  exact q11EdgeS005G003082F02AtU_exact

end Li2Lean.P0.Q11Data
end
