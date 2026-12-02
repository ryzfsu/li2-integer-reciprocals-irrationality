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

def q11EdgeS005G003082F00U : Rat := ((15652326913198535290149 : Rat) / 8202764188675058005000)
def q11EdgeS005G003082F00LogArgument : Rat := ((328973416206793546519500829221508547616442201 : Rat) / 67285340335009982600929153190114580025000000)
def q11EdgeS005G003082F00AtanArgument : Rat := ((15652326913198535290149 : Rat) / 9163955391050000000000)
theorem q11EdgeS005G003082F00U_exact : q11EdgeS005G003082X + frequencyEdge 0 = q11EdgeS005G003082F00U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 2 + (1 : Int) * 8202764188675058005000) * (8202764188675058005000 : Int) = (15652326913198535290149 : Int) * 8202764188675058005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X + frequencyEdge 0) = N3.frac (15652326913198535290149) (8202764188675058005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082F00U = N3.frac (15652326913198535290149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15652326913198535290149 : Int) * 8202764188675058005000 = (15652326913198535290149 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X + frequencyEdge 0) = q11EdgeS005G003082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082F00LogArgument_exact : q11EdgeS005G003082F00U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082F00LogArgument := by
  have hBridge1 : q11EdgeS005G003082F00U = N3.frac (15652326913198535290149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15652326913198535290149 : Int) * (15652326913198535290149 : Int) * (67285340335009982600929153190114580025000000 : Int) = (244995337797639188099398329221508547616442201 : Int) * 8202764188675058005000 * 8202764188675058005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F00U * q11EdgeS005G003082F00U) = N3.frac (244995337797639188099398329221508547616442201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00U ^ 2) = (q11EdgeS005G003082F00U * q11EdgeS005G003082F00U) := pow_two q11EdgeS005G003082F00U
  have hBridge8 : (q11EdgeS005G003082F00U ^ 2) = N3.frac (244995337797639188099398329221508547616442201) (67285340335009982600929153190114580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((244995337797639188099398329221508547616442201 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 67285340335009982600929153190114580025000000) * (67285340335009982600929153190114580025000000 : Int) = (328973416206793546519500829221508547616442201 : Int) * 67285340335009982600929153190114580025000000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082F00U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (328973416206793546519500829221508547616442201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082F00LogArgument = N3.frac (328973416206793546519500829221508547616442201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (328973416206793546519500829221508547616442201 : Int) * 67285340335009982600929153190114580025000000 = (328973416206793546519500829221508547616442201 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082F00U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082F00AtanArgument_exact : q11EdgeS005G003082F00U / q11EdgeS005G003082Y = q11EdgeS005G003082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G003082F00U = N3.frac (15652326913198535290149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (15652326913198535290149 : Int) * 1640552837735011601 * (9163955391050000000000 : Int) = (15652326913198535290149 : Int) * 8202764188675058005000 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F00U / q11EdgeS005G003082Y) = N3.frac (15652326913198535290149) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082F00AtanArgument = N3.frac (15652326913198535290149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15652326913198535290149 : Int) * 9163955391050000000000 = (15652326913198535290149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082F00U / q11EdgeS005G003082Y) = q11EdgeS005G003082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082F00LogK : Int := 2
def q11EdgeS005G003082F00LogDown : Rat := ((20999077315 : Rat) / 17179869184)
def q11EdgeS005G003082F00LogUp : Rat := ((1343940948161 : Rat) / 1099511627776)
def q11EdgeS005G003082F00LogY : Rat := ((3819208131 : Rat) / 38178946499)
theorem q11EdgeS005G003082F00LogK_exact : logRed q11EdgeS005G003082F00LogArgument = q11EdgeS005G003082F00LogK := by
  have hBridge1 : q11EdgeS005G003082F00LogArgument = N3.frac (328973416206793546519500829221508547616442201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (67285340335009982600929153190114580025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-6373196605650202703419279238728711473602199 : Int) * 328973416206793546519500829221508547616442201 + (31160015674727536550303133462388635135444238 : Int) * 67285340335009982600929153190114580025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082F00LogArgument.num = (328973416206793546519500829221508547616442201 : Int) ∧ q11EdgeS005G003082F00LogArgument.den = (67285340335009982600929153190114580025000000 : Nat) := N3.canonical hInt2 (-6373196605650202703419279238728711473602199) (31160015674727536550303133462388635135444238) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 328973416206793546519500829221508547616442201 := by decide +kernel
  have hInt6 : (328973416206793546519500829221508547616442201 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 328973416206793546519500829221508547616442201 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 67285340335009982600929153190114580025000000 := by decide +kernel
  have hInt9 : (67285340335009982600929153190114580025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 67285340335009982600929153190114580025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (269141361340039930403716612760458320100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (328973416206793546519500829221508547616442201 : Int) * 1 * (269141361340039930403716612760458320100000000 : Int) = (328973416206793546519500829221508547616442201 : Int) * 67285340335009982600929153190114580025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082F00LogArgument / pow2z (2 : Int)) = N3.frac (328973416206793546519500829221508547616442201) (269141361340039930403716612760458320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (269141361340039930403716612760458320100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (328973416206793546519500829221508547616442201 : Int) * 3 ≤ (4 : Int) * 269141361340039930403716612760458320100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082F00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (269141361340039930403716612760458320100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 269141361340039930403716612760458320100000000 ≤ (328973416206793546519500829221508547616442201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 145 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 328973416206793546519500829221508547616442201 : Int) - (Nat.log2 67285340335009982600929153190114580025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082F00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G003082F00LogDown_exact : rdn (q11EdgeS005G003082F00LogArgument / pow2z q11EdgeS005G003082F00LogK) = q11EdgeS005G003082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G003082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G003082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F00LogArgument = N3.frac (328973416206793546519500829221508547616442201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (269141361340039930403716612760458320100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (328973416206793546519500829221508547616442201 : Int) * 1 * (269141361340039930403716612760458320100000000 : Int) = (328973416206793546519500829221508547616442201 : Int) * 67285340335009982600929153190114580025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F00LogArgument / pow2z q11EdgeS005G003082F00LogK) = N3.frac (328973416206793546519500829221508547616442201) (269141361340039930403716612760458320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (269141361340039930403716612760458320100000000 : Nat) := by decide +kernel
  have hInt17 : (1343940948160 : Int) * 269141361340039930403716612760458320100000000 ≤ (328973416206793546519500829221508547616442201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (328973416206793546519500829221508547616442201 : Int) * 1099511627776 < ((1343940948160 : Int)+1) * 269141361340039930403716612760458320100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082F00LogArgument / pow2z q11EdgeS005G003082F00LogK)) = N3.frac (1343940948160) 1099511627776 := root129_rdn_cert (1343940948160 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082F00LogDown = N3.frac (20999077315) (17179869184) := by simp only [q11EdgeS005G003082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1343940948160 : Int) * 17179869184 = (20999077315 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082F00LogArgument / pow2z q11EdgeS005G003082F00LogK)) = q11EdgeS005G003082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082F00LogUp_exact : rup (q11EdgeS005G003082F00LogArgument / pow2z q11EdgeS005G003082F00LogK) = q11EdgeS005G003082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G003082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G003082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F00LogArgument = N3.frac (328973416206793546519500829221508547616442201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (269141361340039930403716612760458320100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (328973416206793546519500829221508547616442201 : Int) * 1 * (269141361340039930403716612760458320100000000 : Int) = (328973416206793546519500829221508547616442201 : Int) * 67285340335009982600929153190114580025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F00LogArgument / pow2z q11EdgeS005G003082F00LogK) = N3.frac (328973416206793546519500829221508547616442201) (269141361340039930403716612760458320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (269141361340039930403716612760458320100000000 : Nat) := by decide +kernel
  have hInt17 : ((1343940948161 : Int)-1) * 269141361340039930403716612760458320100000000 < (328973416206793546519500829221508547616442201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (328973416206793546519500829221508547616442201 : Int) * 1099511627776 ≤ (1343940948161 : Int) * 269141361340039930403716612760458320100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082F00LogArgument / pow2z q11EdgeS005G003082F00LogK)) = N3.frac (1343940948161) 1099511627776 := root129_rup_cert (1343940948161 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082F00LogUp = N3.frac (1343940948161) (1099511627776) := by simp only [q11EdgeS005G003082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1343940948161 : Int) * 1099511627776 = (1343940948161 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082F00LogArgument / pow2z q11EdgeS005G003082F00LogK)) = q11EdgeS005G003082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082F00LogY_exact : logCoordinate q11EdgeS005G003082F00LogDown = q11EdgeS005G003082F00LogY := by
  have hBridge1 : q11EdgeS005G003082F00LogDown = N3.frac (20999077315) (17179869184) := by simp only [q11EdgeS005G003082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((20999077315 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (3819208131 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082F00LogDown - (1 : Rat)) = N3.frac (3819208131) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((20999077315 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (38178946499 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082F00LogDown + (1 : Rat)) = N3.frac (38178946499) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3819208131 : Int) * 17179869184 * (38178946499 : Int) = (3819208131 : Int) * 17179869184 * (38178946499 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082F00LogDown - (1 : Rat)) / (q11EdgeS005G003082F00LogDown + (1 : Rat))) = N3.frac (3819208131) (38178946499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082F00LogDown = ((q11EdgeS005G003082F00LogDown - (1 : Rat)) / (q11EdgeS005G003082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082F00LogDown = N3.frac (3819208131) (38178946499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3819208131 : Int) * 38178946499 = (3819208131 : Int) * 38178946499 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082F00LogDown = q11EdgeS005G003082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082F00LogH0 : Rat := ((2541880319592373574817972667404671066719071641903387551874830943363758130244852030392118844856416777436028652 : Rat) / 2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385)
def q11EdgeS005G003082F00LogH1 : Rat := ((1748520337131147978666670374529205893464026218470293504875536999726760774532084569458241 : Rat) / 5214029781486795675586573718308832652675891418730184937169581511873110209147551699341155)
def q11EdgeS005G003082F00LogH2 : Rat := ((240188245173853186204756481943568009876945820781525841119341716832 : Rat) / 1192351690890294729587189956142867591725212248757977197086127335385)
def q11EdgeS005G003082F00LogH3 : Rat := ((23554993644205057703484343436305560336364391 : Rat) / 163601200723891034857913169564133845243978077)
def q11EdgeS005G003082F00LogH4 : Rat := ((16165228670239616545460 : Rat) / 144305563621576931343099)
def q11EdgeS005G003082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082F00LogP1 : Rat := ((14586350747896513161 : Rat) / 1457631955773504357001)
def q11EdgeS005G003082F00LogP2 : Rat := ((212761628140661168841099098381846211921 : Rat) / 2124690918492091361791080124209530457714001)
def q11EdgeS005G003082F00LogP3 : Rat := ((3103415733753212860983149655090757443897557587452171592281 : Rat) / 3097017378935830466460233652319136601883668178592148563860071001)
def q11EdgeS005G003082F00LogP4 : Rat := ((45267510409064982577815799381851719259612424405121380444746424074417242510241 : Rat) / 4514311499122766818689674214986002296689083479420073538674962347942086761166711428001)
def q11EdgeS005G003082F00LogP5 : Rat := ((660287784310678203042896721527122534245247704518842992514207108394657931369336266815786733781801 : Rat) / 6580204699437138996366936487953751628378315923981282806387389275687125608941880715500351151636632011785001)
def q11EdgeS005G003082F00LogP6 : Rat := ((9631189216506992575713426588954781916561519306418998528241502178926739840194157205928286850725823520759934898782961 : Rat) / 9591516645430561319854158196300730618828389955414894603632718070379673187097972285310085671169346300490156940379965252761142001)
theorem q11EdgeS005G003082F00LogH6_exact : hsum (q11EdgeS005G003082F00LogY ^ 2) 6 0 = q11EdgeS005G003082F00LogH6 := by
  have hBridge1 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge8 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082F00LogH5_exact : hsum (q11EdgeS005G003082F00LogY ^ 2) 5 1 = q11EdgeS005G003082F00LogH5 := by
  have hBridge1 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge8 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14586350747896513161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1457631955773504357001 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH6)) = q11EdgeS005G003082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F00LogY ^ 2) 5 0 q11EdgeS005G003082F00LogH6 q11EdgeS005G003082F00LogH5 q11EdgeS005G003082F00LogH6_exact hBridge32
theorem q11EdgeS005G003082F00LogH4_exact : hsum (q11EdgeS005G003082F00LogY ^ 2) 4 2 = q11EdgeS005G003082F00LogH4 := by
  have hBridge1 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge8 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F00LogH4 = N3.frac (16165228670239616545460) (144305563621576931343099) := by simp only [q11EdgeS005G003082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16033951513508547927011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14586350747896513161 : Int) * (1 : Int) * (16033951513508547927011 : Int) = (14586350747896513161 : Int) * 1457631955773504357001 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH5) = N3.frac (14586350747896513161) (16033951513508547927011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16033951513508547927011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (144305563621576931343099 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16033951513508547927011 + (14586350747896513161 : Int) * 9) * (144305563621576931343099 : Int) = (16165228670239616545460 : Int) * 9 * 16033951513508547927011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH5)) = N3.frac (16165228670239616545460) (144305563621576931343099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144305563621576931343099 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (144305563621576931343099 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16165228670239616545460 : Int) * 144305563621576931343099 = (16165228670239616545460 : Int) * 144305563621576931343099 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH5)) = q11EdgeS005G003082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F00LogY ^ 2) 4 1 q11EdgeS005G003082F00LogH5 q11EdgeS005G003082F00LogH4 q11EdgeS005G003082F00LogH5_exact hBridge32
theorem q11EdgeS005G003082F00LogH3_exact : hsum (q11EdgeS005G003082F00LogY ^ 2) 3 3 = q11EdgeS005G003082F00LogH3 := by
  have hBridge1 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge8 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F00LogH3 = N3.frac (23554993644205057703484343436305560336364391) (163601200723891034857913169564133845243978077) := by simp only [q11EdgeS005G003082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F00LogH4 = N3.frac (16165228670239616545460) (144305563621576931343099) := by simp only [q11EdgeS005G003082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (144305563621576931343099 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23371600103413004979701881366304835034854011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14586350747896513161 : Int) * (16165228670239616545460 : Int) * (23371600103413004979701881366304835034854011 : Int) = (26199077256007531968923152857246471644340 : Int) * 1457631955773504357001 * 144305563621576931343099 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH4) = N3.frac (26199077256007531968923152857246471644340) (23371600103413004979701881366304835034854011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23371600103413004979701881366304835034854011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (163601200723891034857913169564133845243978077 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 23371600103413004979701881366304835034854011 + (26199077256007531968923152857246471644340 : Int) * 7) * (163601200723891034857913169564133845243978077 : Int) = (23554993644205057703484343436305560336364391 : Int) * 7 * 23371600103413004979701881366304835034854011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH4)) = N3.frac (23554993644205057703484343436305560336364391) (163601200723891034857913169564133845243978077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (163601200723891034857913169564133845243978077 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (163601200723891034857913169564133845243978077 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23554993644205057703484343436305560336364391 : Int) * 163601200723891034857913169564133845243978077 = (23554993644205057703484343436305560336364391 : Int) * 163601200723891034857913169564133845243978077 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH4)) = q11EdgeS005G003082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F00LogY ^ 2) 3 2 q11EdgeS005G003082F00LogH4 q11EdgeS005G003082F00LogH3 q11EdgeS005G003082F00LogH4_exact hBridge32
theorem q11EdgeS005G003082F00LogH2_exact : hsum (q11EdgeS005G003082F00LogY ^ 2) 2 4 = q11EdgeS005G003082F00LogH2 := by
  have hBridge1 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge8 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F00LogH2 = N3.frac (240188245173853186204756481943568009876945820781525841119341716832) (1192351690890294729587189956142867591725212248757977197086127335385) := by simp only [q11EdgeS005G003082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F00LogH3 = N3.frac (23554993644205057703484343436305560336364391) (163601200723891034857913169564133845243978077) := by simp only [q11EdgeS005G003082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (163601200723891034857913169564133845243978077 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (238470338178058945917437991228573518345042449751595439417225467077 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14586350747896513161 : Int) * (23554993644205057703484343436305560336364391 : Int) * (238470338178058945917437991228573518345042449751595439417225467077 : Int) = (343581399158848057463698142998898306380674205986080340423249951 : Int) * 1457631955773504357001 * 163601200723891034857913169564133845243978077 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH3) = N3.frac (343581399158848057463698142998898306380674205986080340423249951) (238470338178058945917437991228573518345042449751595439417225467077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (238470338178058945917437991228573518345042449751595439417225467077 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1192351690890294729587189956142867591725212248757977197086127335385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 238470338178058945917437991228573518345042449751595439417225467077 + (343581399158848057463698142998898306380674205986080340423249951 : Int) * 5) * (1192351690890294729587189956142867591725212248757977197086127335385 : Int) = (240188245173853186204756481943568009876945820781525841119341716832 : Int) * 5 * 238470338178058945917437991228573518345042449751595439417225467077 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH3)) = N3.frac (240188245173853186204756481943568009876945820781525841119341716832) (1192351690890294729587189956142867591725212248757977197086127335385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1192351690890294729587189956142867591725212248757977197086127335385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1192351690890294729587189956142867591725212248757977197086127335385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (240188245173853186204756481943568009876945820781525841119341716832 : Int) * 1192351690890294729587189956142867591725212248757977197086127335385 = (240188245173853186204756481943568009876945820781525841119341716832 : Int) * 1192351690890294729587189956142867591725212248757977197086127335385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH3)) = q11EdgeS005G003082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F00LogY ^ 2) 2 3 q11EdgeS005G003082F00LogH3 q11EdgeS005G003082F00LogH2 q11EdgeS005G003082F00LogH3_exact hBridge32
theorem q11EdgeS005G003082F00LogH1_exact : hsum (q11EdgeS005G003082F00LogY ^ 2) 1 5 = q11EdgeS005G003082F00LogH1 := by
  have hBridge1 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge8 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F00LogH1 = N3.frac (1748520337131147978666670374529205893464026218470293504875536999726760774532084569458241) (5214029781486795675586573718308832652675891418730184937169581511873110209147551699341155) := by simp only [q11EdgeS005G003082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F00LogH2 = N3.frac (240188245173853186204756481943568009876945820781525841119341716832) (1192351690890294729587189956142867591725212248757977197086127335385) := by simp only [q11EdgeS005G003082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1192351690890294729587189956142867591725212248757977197086127335385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1738009927162265225195524572769610884225297139576728312389860503957703403049183899780385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14586350747896513161 : Int) * (240188245173853186204756481943568009876945820781525841119341716832 : Int) * (1738009927162265225195524572769610884225297139576728312389860503957703403049183899780385 : Int) = (3503469989627584490381933919865003079576359631188397495225498589685790494300223225952 : Int) * 1457631955773504357001 * 1192351690890294729587189956142867591725212248757977197086127335385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH2) = N3.frac (3503469989627584490381933919865003079576359631188397495225498589685790494300223225952) (1738009927162265225195524572769610884225297139576728312389860503957703403049183899780385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1738009927162265225195524572769610884225297139576728312389860503957703403049183899780385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5214029781486795675586573718308832652675891418730184937169581511873110209147551699341155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1738009927162265225195524572769610884225297139576728312389860503957703403049183899780385 + (3503469989627584490381933919865003079576359631188397495225498589685790494300223225952 : Int) * 3) * (5214029781486795675586573718308832652675891418730184937169581511873110209147551699341155 : Int) = (1748520337131147978666670374529205893464026218470293504875536999726760774532084569458241 : Int) * 3 * 1738009927162265225195524572769610884225297139576728312389860503957703403049183899780385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH2)) = N3.frac (1748520337131147978666670374529205893464026218470293504875536999726760774532084569458241) (5214029781486795675586573718308832652675891418730184937169581511873110209147551699341155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5214029781486795675586573718308832652675891418730184937169581511873110209147551699341155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5214029781486795675586573718308832652675891418730184937169581511873110209147551699341155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1748520337131147978666670374529205893464026218470293504875536999726760774532084569458241 : Int) * 5214029781486795675586573718308832652675891418730184937169581511873110209147551699341155 = (1748520337131147978666670374529205893464026218470293504875536999726760774532084569458241 : Int) * 5214029781486795675586573718308832652675891418730184937169581511873110209147551699341155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH2)) = q11EdgeS005G003082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F00LogY ^ 2) 1 4 q11EdgeS005G003082F00LogH2 q11EdgeS005G003082F00LogH1 q11EdgeS005G003082F00LogH2_exact hBridge32
theorem q11EdgeS005G003082F00LogH0_exact : hsum (q11EdgeS005G003082F00LogY ^ 2) 0 6 = q11EdgeS005G003082F00LogH0 := by
  have hBridge1 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge8 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082F00LogH0 = N3.frac (2541880319592373574817972667404671066719071641903387551874830943363758130244852030392118844856416777436028652) (2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385) := by simp only [q11EdgeS005G003082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082F00LogH1 = N3.frac (1748520337131147978666670374529205893464026218470293504875536999726760774532084569458241) (5214029781486795675586573718308832652675891418730184937169581511873110209147551699341155) := by simp only [q11EdgeS005G003082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5214029781486795675586573718308832652675891418730184937169581511873110209147551699341155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14586350747896513161 : Int) * (1748520337131147978666670374529205893464026218470293504875536999726760774532084569458241 : Int) * (2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 : Int) = (8501510309075061216702119542476689793420011170593671415686072224214770802227954924483651476313452898803267 : Int) * 1457631955773504357001 * 5214029781486795675586573718308832652675891418730184937169581511873110209147551699341155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH1) = N3.frac (8501510309075061216702119542476689793420011170593671415686072224214770802227954924483651476313452898803267) (2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 + (8501510309075061216702119542476689793420011170593671415686072224214770802227954924483651476313452898803267 : Int) * 1) * (2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 : Int) = (2541880319592373574817972667404671066719071641903387551874830943363758130244852030392118844856416777436028652 : Int) * 1 * 2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH1)) = N3.frac (2541880319592373574817972667404671066719071641903387551874830943363758130244852030392118844856416777436028652) (2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2541880319592373574817972667404671066719071641903387551874830943363758130244852030392118844856416777436028652 : Int) * 2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 = (2541880319592373574817972667404671066719071641903387551874830943363758130244852030392118844856416777436028652 : Int) * 2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082F00LogY ^ 2) * q11EdgeS005G003082F00LogH1)) = q11EdgeS005G003082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082F00LogY ^ 2) 0 5 q11EdgeS005G003082F00LogH1 q11EdgeS005G003082F00LogH0 q11EdgeS005G003082F00LogH1_exact hBridge32
theorem q11EdgeS005G003082F00LogP0_exact : (q11EdgeS005G003082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082F00LogP0 := by
  have hBridge1 : q11EdgeS005G003082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082F00LogP1_exact : (q11EdgeS005G003082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082F00LogP1 := by
  have hBridge1 : q11EdgeS005G003082F00LogP1 = N3.frac (14586350747896513161) (1457631955773504357001) := by simp only [q11EdgeS005G003082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge10 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (14586350747896513161 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 1 * 1457631955773504357001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F00LogP0 * (q11EdgeS005G003082F00LogY ^ 2)) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14586350747896513161 : Int) * 1457631955773504357001 = (14586350747896513161 : Int) * 1457631955773504357001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F00LogP0 * (q11EdgeS005G003082F00LogY ^ 2)) = q11EdgeS005G003082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F00LogY ^ 2) 0 q11EdgeS005G003082F00LogP0 q11EdgeS005G003082F00LogP1 q11EdgeS005G003082F00LogP0_exact hBridge19
theorem q11EdgeS005G003082F00LogP2_exact : (q11EdgeS005G003082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082F00LogP2 := by
  have hBridge1 : q11EdgeS005G003082F00LogP2 = N3.frac (212761628140661168841099098381846211921) (2124690918492091361791080124209530457714001) := by simp only [q11EdgeS005G003082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F00LogP1 = N3.frac (14586350747896513161) (1457631955773504357001) := by simp only [q11EdgeS005G003082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge10 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge9.trans hBridge8
  have hInt11 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2124690918492091361791080124209530457714001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14586350747896513161 : Int) * (14586350747896513161 : Int) * (2124690918492091361791080124209530457714001 : Int) = (212761628140661168841099098381846211921 : Int) * 1457631955773504357001 * 1457631955773504357001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F00LogP1 * (q11EdgeS005G003082F00LogY ^ 2)) = N3.frac (212761628140661168841099098381846211921) (2124690918492091361791080124209530457714001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2124690918492091361791080124209530457714001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2124690918492091361791080124209530457714001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (212761628140661168841099098381846211921 : Int) * 2124690918492091361791080124209530457714001 = (212761628140661168841099098381846211921 : Int) * 2124690918492091361791080124209530457714001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F00LogP1 * (q11EdgeS005G003082F00LogY ^ 2)) = q11EdgeS005G003082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F00LogY ^ 2) 1 q11EdgeS005G003082F00LogP1 q11EdgeS005G003082F00LogP2 q11EdgeS005G003082F00LogP1_exact hBridge19
theorem q11EdgeS005G003082F00LogP3_exact : (q11EdgeS005G003082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082F00LogP3 := by
  have hBridge1 : q11EdgeS005G003082F00LogP3 = N3.frac (3103415733753212860983149655090757443897557587452171592281) (3097017378935830466460233652319136601883668178592148563860071001) := by simp only [q11EdgeS005G003082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F00LogP2 = N3.frac (212761628140661168841099098381846211921) (2124690918492091361791080124209530457714001) := by simp only [q11EdgeS005G003082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge10 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge9.trans hBridge8
  have hInt11 : (2124690918492091361791080124209530457714001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3097017378935830466460233652319136601883668178592148563860071001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (212761628140661168841099098381846211921 : Int) * (14586350747896513161 : Int) * (3097017378935830466460233652319136601883668178592148563860071001 : Int) = (3103415733753212860983149655090757443897557587452171592281 : Int) * 2124690918492091361791080124209530457714001 * 1457631955773504357001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F00LogP2 * (q11EdgeS005G003082F00LogY ^ 2)) = N3.frac (3103415733753212860983149655090757443897557587452171592281) (3097017378935830466460233652319136601883668178592148563860071001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3097017378935830466460233652319136601883668178592148563860071001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3097017378935830466460233652319136601883668178592148563860071001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3103415733753212860983149655090757443897557587452171592281 : Int) * 3097017378935830466460233652319136601883668178592148563860071001 = (3103415733753212860983149655090757443897557587452171592281 : Int) * 3097017378935830466460233652319136601883668178592148563860071001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F00LogP2 * (q11EdgeS005G003082F00LogY ^ 2)) = q11EdgeS005G003082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F00LogY ^ 2) 2 q11EdgeS005G003082F00LogP2 q11EdgeS005G003082F00LogP3 q11EdgeS005G003082F00LogP2_exact hBridge19
theorem q11EdgeS005G003082F00LogP4_exact : (q11EdgeS005G003082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082F00LogP4 := by
  have hBridge1 : q11EdgeS005G003082F00LogP4 = N3.frac (45267510409064982577815799381851719259612424405121380444746424074417242510241) (4514311499122766818689674214986002296689083479420073538674962347942086761166711428001) := by simp only [q11EdgeS005G003082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F00LogP3 = N3.frac (3103415733753212860983149655090757443897557587452171592281) (3097017378935830466460233652319136601883668178592148563860071001) := by simp only [q11EdgeS005G003082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge10 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge9.trans hBridge8
  have hInt11 : (3097017378935830466460233652319136601883668178592148563860071001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4514311499122766818689674214986002296689083479420073538674962347942086761166711428001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3103415733753212860983149655090757443897557587452171592281 : Int) * (14586350747896513161 : Int) * (4514311499122766818689674214986002296689083479420073538674962347942086761166711428001 : Int) = (45267510409064982577815799381851719259612424405121380444746424074417242510241 : Int) * 3097017378935830466460233652319136601883668178592148563860071001 * 1457631955773504357001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F00LogP3 * (q11EdgeS005G003082F00LogY ^ 2)) = N3.frac (45267510409064982577815799381851719259612424405121380444746424074417242510241) (4514311499122766818689674214986002296689083479420073538674962347942086761166711428001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4514311499122766818689674214986002296689083479420073538674962347942086761166711428001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4514311499122766818689674214986002296689083479420073538674962347942086761166711428001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45267510409064982577815799381851719259612424405121380444746424074417242510241 : Int) * 4514311499122766818689674214986002296689083479420073538674962347942086761166711428001 = (45267510409064982577815799381851719259612424405121380444746424074417242510241 : Int) * 4514311499122766818689674214986002296689083479420073538674962347942086761166711428001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F00LogP3 * (q11EdgeS005G003082F00LogY ^ 2)) = q11EdgeS005G003082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F00LogY ^ 2) 3 q11EdgeS005G003082F00LogP3 q11EdgeS005G003082F00LogP4 q11EdgeS005G003082F00LogP3_exact hBridge19
theorem q11EdgeS005G003082F00LogP5_exact : (q11EdgeS005G003082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082F00LogP5 := by
  have hBridge1 : q11EdgeS005G003082F00LogP5 = N3.frac (660287784310678203042896721527122534245247704518842992514207108394657931369336266815786733781801) (6580204699437138996366936487953751628378315923981282806387389275687125608941880715500351151636632011785001) := by simp only [q11EdgeS005G003082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F00LogP4 = N3.frac (45267510409064982577815799381851719259612424405121380444746424074417242510241) (4514311499122766818689674214986002296689083479420073538674962347942086761166711428001) := by simp only [q11EdgeS005G003082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge10 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge9.trans hBridge8
  have hInt11 : (4514311499122766818689674214986002296689083479420073538674962347942086761166711428001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6580204699437138996366936487953751628378315923981282806387389275687125608941880715500351151636632011785001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45267510409064982577815799381851719259612424405121380444746424074417242510241 : Int) * (14586350747896513161 : Int) * (6580204699437138996366936487953751628378315923981282806387389275687125608941880715500351151636632011785001 : Int) = (660287784310678203042896721527122534245247704518842992514207108394657931369336266815786733781801 : Int) * 4514311499122766818689674214986002296689083479420073538674962347942086761166711428001 * 1457631955773504357001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F00LogP4 * (q11EdgeS005G003082F00LogY ^ 2)) = N3.frac (660287784310678203042896721527122534245247704518842992514207108394657931369336266815786733781801) (6580204699437138996366936487953751628378315923981282806387389275687125608941880715500351151636632011785001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6580204699437138996366936487953751628378315923981282806387389275687125608941880715500351151636632011785001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6580204699437138996366936487953751628378315923981282806387389275687125608941880715500351151636632011785001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (660287784310678203042896721527122534245247704518842992514207108394657931369336266815786733781801 : Int) * 6580204699437138996366936487953751628378315923981282806387389275687125608941880715500351151636632011785001 = (660287784310678203042896721527122534245247704518842992514207108394657931369336266815786733781801 : Int) * 6580204699437138996366936487953751628378315923981282806387389275687125608941880715500351151636632011785001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F00LogP4 * (q11EdgeS005G003082F00LogY ^ 2)) = q11EdgeS005G003082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F00LogY ^ 2) 4 q11EdgeS005G003082F00LogP4 q11EdgeS005G003082F00LogP5 q11EdgeS005G003082F00LogP4_exact hBridge19
theorem q11EdgeS005G003082F00LogP6_exact : (q11EdgeS005G003082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082F00LogP6 := by
  have hBridge1 : q11EdgeS005G003082F00LogP6 = N3.frac (9631189216506992575713426588954781916561519306418998528241502178926739840194157205928286850725823520759934898782961) (9591516645430561319854158196300730618828389955414894603632718070379673187097972285310085671169346300490156940379965252761142001) := by simp only [q11EdgeS005G003082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082F00LogP5 = N3.frac (660287784310678203042896721527122534245247704518842992514207108394657931369336266815786733781801) (6580204699437138996366936487953751628378315923981282806387389275687125608941880715500351151636632011785001) := by simp only [q11EdgeS005G003082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge10 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge9.trans hBridge8
  have hInt11 : (6580204699437138996366936487953751628378315923981282806387389275687125608941880715500351151636632011785001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9591516645430561319854158196300730618828389955414894603632718070379673187097972285310085671169346300490156940379965252761142001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (660287784310678203042896721527122534245247704518842992514207108394657931369336266815786733781801 : Int) * (14586350747896513161 : Int) * (9591516645430561319854158196300730618828389955414894603632718070379673187097972285310085671169346300490156940379965252761142001 : Int) = (9631189216506992575713426588954781916561519306418998528241502178926739840194157205928286850725823520759934898782961 : Int) * 6580204699437138996366936487953751628378315923981282806387389275687125608941880715500351151636632011785001 * 1457631955773504357001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082F00LogP5 * (q11EdgeS005G003082F00LogY ^ 2)) = N3.frac (9631189216506992575713426588954781916561519306418998528241502178926739840194157205928286850725823520759934898782961) (9591516645430561319854158196300730618828389955414894603632718070379673187097972285310085671169346300490156940379965252761142001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9591516645430561319854158196300730618828389955414894603632718070379673187097972285310085671169346300490156940379965252761142001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9591516645430561319854158196300730618828389955414894603632718070379673187097972285310085671169346300490156940379965252761142001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9631189216506992575713426588954781916561519306418998528241502178926739840194157205928286850725823520759934898782961 : Int) * 9591516645430561319854158196300730618828389955414894603632718070379673187097972285310085671169346300490156940379965252761142001 = (9631189216506992575713426588954781916561519306418998528241502178926739840194157205928286850725823520759934898782961 : Int) * 9591516645430561319854158196300730618828389955414894603632718070379673187097972285310085671169346300490156940379965252761142001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082F00LogP5 * (q11EdgeS005G003082F00LogY ^ 2)) = q11EdgeS005G003082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F00LogY ^ 2) 5 q11EdgeS005G003082F00LogP5 q11EdgeS005G003082F00LogP6 q11EdgeS005G003082F00LogP5_exact hBridge19
def q11EdgeS005G003082F00LogPositive : QI := ⟨((218120368831 : Rat) / 137438953472), ((1744962950651 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G003082F00LogPositive_exact : logPos q11EdgeS005G003082F00LogArgument q11EdgeS005G003082F00LogK = q11EdgeS005G003082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082F00LogArgument q11EdgeS005G003082F00LogK q11EdgeS005G003082F00LogDown q11EdgeS005G003082F00LogUp q11EdgeS005G003082F00LogY q11EdgeS005G003082F00LogH0 q11EdgeS005G003082F00LogP6 q11EdgeS005G003082F00LogPositive
    q11EdgeS005G003082F00LogDown_exact q11EdgeS005G003082F00LogUp_exact q11EdgeS005G003082F00LogY_exact q11EdgeS005G003082F00LogH0_exact q11EdgeS005G003082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F00LogDown = N3.frac (20999077315) (17179869184) := by simp only [q11EdgeS005G003082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082F00LogUp = N3.frac (1343940948161) (1099511627776) := by simp only [q11EdgeS005G003082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082F00LogY = N3.frac (3819208131) (38178946499) := by simp only [q11EdgeS005G003082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082F00LogH0 = N3.frac (2541880319592373574817972667404671066719071641903387551874830943363758130244852030392118844856416777436028652) (2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385) := by simp only [q11EdgeS005G003082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082F00LogP6 = N3.frac (9631189216506992575713426588954781916561519306418998528241502178926739840194157205928286850725823520759934898782961) (9591516645430561319854158196300730618828389955414894603632718070379673187097972285310085671169346300490156940379965252761142001) := by simp only [q11EdgeS005G003082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 17179869184 < (20999077315 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (38178946499 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 38178946499 ≤ (3819208131 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G003082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3819208131 : Int) * (2541880319592373574817972667404671066719071641903387551874830943363758130244852030392118844856416777436028652 : Int) * (96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115 : Int) = (9707969984616071762534338056287678405393921907528938054564538633145265541748495895365439410593954483908497960067369412 : Int) * 38178946499 * 2533378809283298513601270547862194376925651630732793880459144871139543359442624075467635193380103324537225385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogH0) = N3.frac (9707969984616071762534338056287678405393921907528938054564538633145265541748495895365439410593954483908497960067369412) (96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (9707969984616071762534338056287678405393921907528938054564538633145265541748495895365439410593954483908497960067369412 : Int) * (96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115 : Int) = (19415939969232143525068676112575356810787843815057876109129077266290531083496991790730878821187908967816995920134738824 : Int) * 1 * 96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogH0)) = N3.frac (19415939969232143525068676112575356810787843815057876109129077266290531083496991790730878821187908967816995920134738824) (96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (9591516645430561319854158196300730618828389955414894603632718070379673187097972285310085671169346300490156940379965252761142001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (366194000850161353450250732259247934010860262170094256419817354254976059227318300952238524464680979175217279302880226116646652482320804499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3819208131 : Int) * (9631189216506992575713426588954781916561519306418998528241502178926739840194157205928286850725823520759934898782961 : Int) * (366194000850161353450250732259247934010860262170094256419817354254976059227318300952238524464680979175217279302880226116646652482320804499 : Int) = (36783516166883025463521351954407697887063518096788919671936978253411221650991165819573554543192448442157390664462546655455891 : Int) * 38178946499 * 9591516645430561319854158196300730618828389955414894603632718070379673187097972285310085671169346300490156940379965252761142001 := by decide +kernel
  have hBridge31 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogP6) = N3.frac (36783516166883025463521351954407697887063518096788919671936978253411221650991165819573554543192448442157390664462546655455891) (366194000850161353450250732259247934010860262170094256419817354254976059227318300952238524464680979175217279302880226116646652482320804499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (38178946499 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3819208131 : Int) * (3819208131 : Int) * (1457631955773504357001 : Int) = (14586350747896513161 : Int) * 38178946499 * 38178946499 := by decide +kernel
  have hBridge36 : (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) = N3.frac (14586350747896513161) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G003082F00LogY ^ 2) = (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogY) := pow_two q11EdgeS005G003082F00LogY
  have hBridge38 : (q11EdgeS005G003082F00LogY ^ 2) = N3.frac (14586350747896513161) (1457631955773504357001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1457631955773504357001 - (14586350747896513161 : Int) * 1) * (1457631955773504357001 : Int) = (1443045605025607843840 : Int) * 1 * 1457631955773504357001 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G003082F00LogY ^ 2)) = N3.frac (1443045605025607843840) (1457631955773504357001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (366194000850161353450250732259247934010860262170094256419817354254976059227318300952238524464680979175217279302880226116646652482320804499 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1457631955773504357001 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (362529540753070869739597439120758965718855613668421395459817662190997624233295647260650861968596222304307237789751395582006795692052316160 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1443045605025607843840 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (36783516166883025463521351954407697887063518096788919671936978253411221650991165819573554543192448442157390664462546655455891 : Int) * 1457631955773504357001 * (362529540753070869739597439120758965718855613668421395459817662190997624233295647260650861968596222304307237789751395582006795692052316160 : Int) = (36783516166883025463521351954407697887063518096788919671936978253411221650991165819573554543192448442157390664462546655455891 : Int) * 366194000850161353450250732259247934010860262170094256419817354254976059227318300952238524464680979175217279302880226116646652482320804499 * (1443045605025607843840 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogP6) / ((1 : Rat) - (q11EdgeS005G003082F00LogY ^ 2))) = N3.frac (36783516166883025463521351954407697887063518096788919671936978253411221650991165819573554543192448442157390664462546655455891) (362529540753070869739597439120758965718855613668421395459817662190997624233295647260650861968596222304307237789751395582006795692052316160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (362529540753070869739597439120758965718855613668421395459817662190997624233295647260650861968596222304307237789751395582006795692052316160 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (181264770376535434869798719560379482859427806834210697729908831095498812116647823630325430984298111152153618894875697791003397846026158080 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (36783516166883025463521351954407697887063518096788919671936978253411221650991165819573554543192448442157390664462546655455891 : Int) * (181264770376535434869798719560379482859427806834210697729908831095498812116647823630325430984298111152153618894875697791003397846026158080 : Int) = (36783516166883025463521351954407697887063518096788919671936978253411221650991165819573554543192448442157390664462546655455891 : Int) * 1 * 362529540753070869739597439120758965718855613668421395459817662190997624233295647260650861968596222304307237789751395582006795692052316160 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogP6) / ((1 : Rat) - (q11EdgeS005G003082F00LogY ^ 2)))) = N3.frac (36783516166883025463521351954407697887063518096788919671936978253411221650991165819573554543192448442157390664462546655455891) (181264770376535434869798719560379482859427806834210697729908831095498812116647823630325430984298111152153618894875697791003397846026158080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G003082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G003082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G003082F00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G003082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1343940948161 : Int) * 17179869184 - (20999077315 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge70 : (q11EdgeS005G003082F00LogUp - q11EdgeS005G003082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1343940948160 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (20999077315 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 17179869184 * (1343940948160 : Int) = (1 : Int) * 1099511627776 * (20999077315 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G003082F00LogUp - q11EdgeS005G003082F00LogDown) / q11EdgeS005G003082F00LogDown) = N3.frac (1) (1343940948160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (181264770376535434869798719560379482859427806834210697729908831095498812116647823630325430984298111152153618894875697791003397846026158080 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((19415939969232143525068676112575356810787843815057876109129077266290531083496991790730878821187908967816995920134738824 : Int) * 181264770376535434869798719560379482859427806834210697729908831095498812116647823630325430984298111152153618894875697791003397846026158080 - (36783516166883025463521351954407697887063518096788919671936978253411221650991165819573554543192448442157390664462546655455891 : Int) * 96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115) * (13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160 : Int) = (2801808684001315698986997159391186821927568867481559756276499979064321826893955740972086818990851958246908747769689789420515986263947620809 : Int) * 96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115 * 181264770376535434869798719560379482859427806834210697729908831095498812116647823630325430984298111152153618894875697791003397846026158080 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogP6) / ((1 : Rat) - (q11EdgeS005G003082F00LogY ^ 2))))) = N3.frac (2801808684001315698986997159391186821927568867481559756276499979064321826893955740972086818990851958246908747769689789420515986263947620809) (13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G003082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1331080181025812958238077297797128694551080811141416904945657729564038136766613237336641138629050689574797502031844017973638690390016000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2801808684001315698986997159391186821927568867481559756276499979064321826893955740972086818990851958246908747769689789420515986263947620809 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160) * (1331080181025812958238077297797128694551080811141416904945657729564038136766613237336641138629050689574797502031844017973638690390016000000000000000000000 : Int) = (2112470247296132693087734605068356583265944787883364470706975624091763873203275092034815617213060944009264021044856520821196224480066659004818263314926969 : Int) * 13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogP6) / ((1 : Rat) - (q11EdgeS005G003082F00LogY ^ 2))))) + ((q11EdgeS005G003082F00LogK : Rat) * L2.lo)) = N3.frac (2112470247296132693087734605068356583265944787883364470706975624091763873203275092034815617213060944009264021044856520821196224480066659004818263314926969) (1331080181025812958238077297797128694551080811141416904945657729564038136766613237336641138629050689574797502031844017973638690390016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (181264770376535434869798719560379482859427806834210697729908831095498812116647823630325430984298111152153618894875697791003397846026158080 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((19415939969232143525068676112575356810787843815057876109129077266290531083496991790730878821187908967816995920134738824 : Int) * 181264770376535434869798719560379482859427806834210697729908831095498812116647823630325430984298111152153618894875697791003397846026158080 + (36783516166883025463521351954407697887063518096788919671936978253411221650991165819573554543192448442157390664462546655455891 : Int) * 96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115) * (13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160 : Int) = (2801808684006980360476697145312569110128547652956167538063405472693800121544981069106339458527066285646560384829782027582843218448887828023 : Int) * 96721734021327378485029132065255137941383093710459441726844293590526875083450671037448182454108483798598761907819677115 * 181264770376535434869798719560379482859427806834210697729908831095498812116647823630325430984298111152153618894875697791003397846026158080 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogP6) / ((1 : Rat) - (q11EdgeS005G003082F00LogY ^ 2))))) = N3.frac (2801808684006980360476697145312569110128547652956167538063405472693800121544981069106339458527066285646560384829782027582843218448887828023) (13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1343940948160 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2801808684006980360476697145312569110128547652956167538063405472693800121544981069106339458527066285646560384829782027582843218448887828023 : Int) * 1343940948160 + (1 : Int) * 13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160) * (13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160 : Int) = (2801808684017365777587547436740134463824236046840022766875748637577580471701369452703651906100443644019936308798560215908347620445742943799 : Int) * 13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160 * 1343940948160 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogP6) / ((1 : Rat) - (q11EdgeS005G003082F00LogY ^ 2))))) + ((q11EdgeS005G003082F00LogUp - q11EdgeS005G003082F00LogDown) / q11EdgeS005G003082F00LogDown)) = N3.frac (2801808684017365777587547436740134463824236046840022766875748637577580471701369452703651906100443644019936308798560215908347620445742943799) (13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G003082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1331080181025812958238077297797128694551080811141416904945657729564038136766613237336641138629050689574797502031844017973638690390016000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2801808684017365777587547436740134463824236046840022766875748637577580471701369452703651906100443644019936308798560215908347620445742943799 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160) * (1331080181025812958238077297797128694551080811141416904945657729564038136766613237336641138629050689574797502031844017973638690390016000000000000000000000 : Int) = (2112470247297663347864161402170992357770283641926443985301969266971796135267047262265707026531561028944652364607979492890484792165347094609849708176175751 : Int) * 13957387318993228484974501406149220180175941126234223725202979994353408532981882419535058185790954558715828654905428729907261634144014172160 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogP6) / ((1 : Rat) - (q11EdgeS005G003082F00LogY ^ 2))))) + ((q11EdgeS005G003082F00LogUp - q11EdgeS005G003082F00LogDown) / q11EdgeS005G003082F00LogDown)) + ((q11EdgeS005G003082F00LogK : Rat) * L2.hi)) = N3.frac (2112470247297663347864161402170992357770283641926443985301969266971796135267047262265707026531561028944652364607979492890484792165347094609849708176175751) (1331080181025812958238077297797128694551080811141416904945657729564038136766613237336641138629050689574797502031844017973638690390016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1331080181025812958238077297797128694551080811141416904945657729564038136766613237336641138629050689574797502031844017973638690390016000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1744962950648 : Int) * 1331080181025812958238077297797128694551080811141416904945657729564038136766613237336641138629050689574797502031844017973638690390016000000000000000000000 ≤ (2112470247296132693087734605068356583265944787883364470706975624091763873203275092034815617213060944009264021044856520821196224480066659004818263314926969 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2112470247296132693087734605068356583265944787883364470706975624091763873203275092034815617213060944009264021044856520821196224480066659004818263314926969 : Int) * 1099511627776 < ((1744962950648 : Int)+1) * 1331080181025812958238077297797128694551080811141416904945657729564038136766613237336641138629050689574797502031844017973638690390016000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogP6) / ((1 : Rat) - (q11EdgeS005G003082F00LogY ^ 2))))) + ((q11EdgeS005G003082F00LogK : Rat) * L2.lo))) = N3.frac (1744962950648) 1099511627776 := root129_rdn_cert (1744962950648 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1331080181025812958238077297797128694551080811141416904945657729564038136766613237336641138629050689574797502031844017973638690390016000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1744962950651 : Int)-1) * 1331080181025812958238077297797128694551080811141416904945657729564038136766613237336641138629050689574797502031844017973638690390016000000000000000000000 < (2112470247297663347864161402170992357770283641926443985301969266971796135267047262265707026531561028944652364607979492890484792165347094609849708176175751 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2112470247297663347864161402170992357770283641926443985301969266971796135267047262265707026531561028944652364607979492890484792165347094609849708176175751 : Int) * 1099511627776 ≤ (1744962950651 : Int) * 1331080181025812958238077297797128694551080811141416904945657729564038136766613237336641138629050689574797502031844017973638690390016000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogP6) / ((1 : Rat) - (q11EdgeS005G003082F00LogY ^ 2))))) + ((q11EdgeS005G003082F00LogUp - q11EdgeS005G003082F00LogDown) / q11EdgeS005G003082F00LogDown)) + ((q11EdgeS005G003082F00LogK : Rat) * L2.hi))) = N3.frac (1744962950651) 1099511627776 := root129_rup_cert (1744962950651 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G003082F00LogPositive.lo = N3.frac (218120368831) (137438953472) := by simp only [q11EdgeS005G003082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G003082F00LogPositive.hi = N3.frac (1744962950651) (1099511627776) := by simp only [q11EdgeS005G003082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1744962950648 : Int) * 137438953472 = (218120368831 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogP6) / ((1 : Rat) - (q11EdgeS005G003082F00LogY ^ 2))))) + ((q11EdgeS005G003082F00LogK : Rat) * L2.lo))) = q11EdgeS005G003082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1744962950651 : Int) * 1099511627776 = (1744962950651 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082F00LogY * q11EdgeS005G003082F00LogP6) / ((1 : Rat) - (q11EdgeS005G003082F00LogY ^ 2))))) + ((q11EdgeS005G003082F00LogUp - q11EdgeS005G003082F00LogDown) / q11EdgeS005G003082F00LogDown)) + ((q11EdgeS005G003082F00LogK : Rat) * L2.hi))) = q11EdgeS005G003082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G003082F00LogValue : QI := ⟨((218120368831 : Rat) / 137438953472), ((1744962950651 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G003082F00LogValue_exact : logI q11EdgeS005G003082F00LogArgument = q11EdgeS005G003082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082F00LogArgument q11EdgeS005G003082F00LogK q11EdgeS005G003082F00LogPositive q11EdgeS005G003082F00LogValue q11EdgeS005G003082F00LogK_exact q11EdgeS005G003082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F00LogArgument = N3.frac (328973416206793546519500829221508547616442201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 67285340335009982600929153190114580025000000 < (328973416206793546519500829221508547616442201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082F00LogPositive.lo = N3.frac (218120368831) (137438953472) := by simp only [q11EdgeS005G003082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082F00LogPositive.hi = N3.frac (1744962950651) (1099511627776) := by simp only [q11EdgeS005G003082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082F00LogValue.lo = N3.frac (218120368831) (137438953472) := by simp only [q11EdgeS005G003082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082F00LogValue.hi = N3.frac (1744962950651) (1099511627776) := by simp only [q11EdgeS005G003082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (218120368831 : Int) * 137438953472 = (218120368831 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082F00LogPositive.lo = q11EdgeS005G003082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1744962950651 : Int) * 1099511627776 = (1744962950651 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082F00LogPositive.hi = q11EdgeS005G003082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082F00AtanMagnitude : Rat := ((15652326913198535290149 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082F00AtanReduced : Rat := ((9163955391050000000000 : Rat) / 15652326913198535290149)
def q11EdgeS005G003082F00AtanRatio : Rat := ((2675583868901464709851 : Rat) / 40468609217447070580298)
def q11EdgeS005G003082F00AtanDown : Rat := ((72694259373 : Rat) / 1099511627776)
def q11EdgeS005G003082F00AtanUp : Rat := ((36347129687 : Rat) / 549755813888)
def q11EdgeS005G003082F00AtanIndex : Nat := 2
theorem q11EdgeS005G003082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082F00AtanArgument = q11EdgeS005G003082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082F00AtanArgument = N3.frac (15652326913198535290149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9163955391050000000000 ≤ (15652326913198535290149 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082F00AtanMagnitude = N3.frac (15652326913198535290149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (15652326913198535290149 : Int) * 9163955391050000000000 = (15652326913198535290149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082F00AtanArgument = q11EdgeS005G003082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082F00AtanMagnitude = q11EdgeS005G003082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G003082F00AtanMagnitude = N3.frac (15652326913198535290149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9163955391050000000000 < (15652326913198535290149 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G003082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (15652326913198535290149 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (15652326913198535290149 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9163955391050000000000 * (15652326913198535290149 : Int) = (9163955391050000000000 : Int) * 1 * (15652326913198535290149 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G003082F00AtanMagnitude) = N3.frac (9163955391050000000000) (15652326913198535290149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G003082F00AtanReduced = N3.frac (9163955391050000000000) (15652326913198535290149) := by simp only [q11EdgeS005G003082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (15652326913198535290149 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (15652326913198535290149 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9163955391050000000000 : Int) * 15652326913198535290149 = (9163955391050000000000 : Int) * 15652326913198535290149 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G003082F00AtanMagnitude) = q11EdgeS005G003082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G003082F00AtanIndex_exact : atIdx q11EdgeS005G003082F00AtanReduced = q11EdgeS005G003082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G003082F00AtanReduced = N3.frac (9163955391050000000000) (15652326913198535290149) := by simp only [q11EdgeS005G003082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (15652326913198535290149 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 15652326913198535290149 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (15652326913198535290149 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 15652326913198535290149 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (15652326913198535290149 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (9163955391050000000000 : Int) * 8 < (5 : Int) * 15652326913198535290149 := by decide +kernel
  have hBridge37 : q11EdgeS005G003082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G003082F00AtanIndex]
theorem q11EdgeS005G003082F00AtanRatio_exact : (q11EdgeS005G003082F00AtanReduced - (q11EdgeS005G003082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082F00AtanReduced * ((q11EdgeS005G003082F00AtanIndex : Rat) / 4)) = q11EdgeS005G003082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G003082F00AtanReduced = N3.frac (9163955391050000000000) (15652326913198535290149) := by simp only [q11EdgeS005G003082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G003082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G003082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G003082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15652326913198535290149 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31304653826397070580298 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9163955391050000000000 : Int) * 2 - (1 : Int) * 15652326913198535290149) * (31304653826397070580298 : Int) = (2675583868901464709851 : Int) * 15652326913198535290149 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082F00AtanReduced - ((q11EdgeS005G003082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2675583868901464709851) (31304653826397070580298) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15652326913198535290149 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15652326913198535290149 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9163955391050000000000 : Int) * (1 : Int) * (15652326913198535290149 : Int) = (4581977695525000000000 : Int) * 15652326913198535290149 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082F00AtanReduced * ((q11EdgeS005G003082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4581977695525000000000) (15652326913198535290149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15652326913198535290149 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15652326913198535290149 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 15652326913198535290149 + (4581977695525000000000 : Int) * 1) * (15652326913198535290149 : Int) = (20234304608723535290149 : Int) * 1 * 15652326913198535290149 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082F00AtanReduced * ((q11EdgeS005G003082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20234304608723535290149) (15652326913198535290149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31304653826397070580298 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (15652326913198535290149 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40468609217447070580298 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20234304608723535290149 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2675583868901464709851 : Int) * 15652326913198535290149 * (40468609217447070580298 : Int) = (2675583868901464709851 : Int) * 31304653826397070580298 * (20234304608723535290149 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082F00AtanReduced - ((q11EdgeS005G003082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082F00AtanReduced * ((q11EdgeS005G003082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2675583868901464709851) (40468609217447070580298) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082F00AtanRatio = N3.frac (2675583868901464709851) (40468609217447070580298) := by simp only [q11EdgeS005G003082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (40468609217447070580298 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (40468609217447070580298 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2675583868901464709851 : Int) * 40468609217447070580298 = (2675583868901464709851 : Int) * 40468609217447070580298 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082F00AtanReduced - ((q11EdgeS005G003082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082F00AtanReduced * ((q11EdgeS005G003082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082F00AtanDown_exact : rdn q11EdgeS005G003082F00AtanRatio = q11EdgeS005G003082F00AtanDown := by
  have hBridge1 : q11EdgeS005G003082F00AtanRatio = N3.frac (2675583868901464709851) (40468609217447070580298) := by simp only [q11EdgeS005G003082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (40468609217447070580298 : Nat) := by decide +kernel
  have hInt3 : (72694259373 : Int) * 40468609217447070580298 ≤ (2675583868901464709851 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2675583868901464709851 : Int) * 1099511627776 < ((72694259373 : Int)+1) * 40468609217447070580298 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082F00AtanRatio) = N3.frac (72694259373) 1099511627776 := root129_rdn_cert (72694259373 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (72694259373 : Int) * 1099511627776 = (72694259373 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082F00AtanRatio) = q11EdgeS005G003082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082F00AtanUp_exact : rup q11EdgeS005G003082F00AtanRatio = q11EdgeS005G003082F00AtanUp := by
  have hBridge1 : q11EdgeS005G003082F00AtanRatio = N3.frac (2675583868901464709851) (40468609217447070580298) := by simp only [q11EdgeS005G003082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (40468609217447070580298 : Nat) := by decide +kernel
  have hInt3 : ((72694259374 : Int)-1) * 40468609217447070580298 < (2675583868901464709851 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2675583868901464709851 : Int) * 1099511627776 ≤ (72694259374 : Int) * 40468609217447070580298 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082F00AtanRatio) = N3.frac (72694259374) 1099511627776 := root129_rup_cert (72694259374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082F00AtanUp = N3.frac (36347129687) (549755813888) := by simp only [q11EdgeS005G003082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (72694259374 : Int) * 549755813888 = (36347129687 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082F00AtanRatio) = q11EdgeS005G003082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082F00AtanH0 : Rat := ((992721424316440098489165766170531879703991925594487377988218608091228083137675131779750127182946619519124862018397527691717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G003082F00AtanH1 : Rat := ((820204913740639293626137595107718203202126153004237534289182046338450365734838649653743277726949001 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G003082F00AtanH2 : Rat := ((135623884785302443861984491403027565625428762733076095683944591869862807157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G003082F00AtanH3 : Rat := ((16022056198109197426066013450731128906461455240311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G003082F00AtanH4 : Rat := ((13250623917648819936589775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G003082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082F00AtanP1 : Rat := ((5284455345788998353129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G003082F00AtanP2 : Rat := ((27925468301637922154400001450250274184090641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G003082F00AtanP3 : Rat := ((147570890250251738483861416124857917805195979753054364921461965689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G003082F00AtanP4 : Rat := ((779831779865784376403812681021710459778417226165955593049051711830081136060632103790881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G003082F00AtanP5 : Rat := ((4120986217927893620536380534242384353021200172312602476423889455524120311588371867990603967290696706808016649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G003082F00AtanP6 : Rat := ((21777167649251843606847292242606233015014942595136218258976153496204073186717516575030265282718547301703934955331587803435813244721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G003082F00AtanH6_exact : hsum (-q11EdgeS005G003082F00AtanDown ^ 2) 6 0 = q11EdgeS005G003082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge8 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (-5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082F00AtanH5_exact : hsum (-q11EdgeS005G003082F00AtanDown ^ 2) 5 1 = q11EdgeS005G003082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge8 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (-5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5284455345788998353129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH6)) = q11EdgeS005G003082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F00AtanDown ^ 2) 5 0 q11EdgeS005G003082F00AtanH6 q11EdgeS005G003082F00AtanH5 q11EdgeS005G003082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d03d4da0475a7379 : q11EdgeS005G003082F00AtanH4 = N3.frac (13250623917648819936589775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanH4_exact : hsum (-q11EdgeS005G003082F00AtanDown ^ 2) 4 2 = q11EdgeS005G003082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge8 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (-5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F00AtanH4 = N3.frac (13250623917648819936589775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d03d4da0475a7379
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5284455345788998353129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5284455345788998353129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH5) = N3.frac (-5284455345788998353129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5284455345788998353129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13250623917648819936589775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH5)) = N3.frac (13250623917648819936589775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13250623917648819936589775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13250623917648819936589775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH5)) = q11EdgeS005G003082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F00AtanDown ^ 2) 4 1 q11EdgeS005G003082F00AtanH5 q11EdgeS005G003082F00AtanH4 q11EdgeS005G003082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_461de676e4f143f7 : q11EdgeS005G003082F00AtanH3 = N3.frac (16022056198109197426066013450731128906461455240311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanH3_exact : hsum (-q11EdgeS005G003082F00AtanDown ^ 2) 3 3 = q11EdgeS005G003082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge8 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (-5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F00AtanH3 = N3.frac (16022056198109197426066013450731128906461455240311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_461de676e4f143f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F00AtanH4 = N3.frac (13250623917648819936589775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d03d4da0475a7379
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5284455345788998353129 : Int) * (13250623917648819936589775 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7780258932962096310645672735426329964828961775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH4) = N3.frac (-7780258932962096310645672735426329964828961775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7780258932962096310645672735426329964828961775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16022056198109197426066013450731128906461455240311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH4)) = N3.frac (16022056198109197426066013450731128906461455240311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16022056198109197426066013450731128906461455240311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16022056198109197426066013450731128906461455240311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH4)) = q11EdgeS005G003082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F00AtanDown ^ 2) 3 2 q11EdgeS005G003082F00AtanH4 q11EdgeS005G003082F00AtanH3 q11EdgeS005G003082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ac348846bb6f687c : q11EdgeS005G003082F00AtanH2 = N3.frac (135623884785302443861984491403027565625428762733076095683944591869862807157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanH2_exact : hsum (-q11EdgeS005G003082F00AtanDown ^ 2) 2 4 = q11EdgeS005G003082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge8 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (-5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F00AtanH2 = N3.frac (135623884785302443861984491403027565625428762733076095683944591869862807157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac348846bb6f687c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F00AtanH3 = N3.frac (16022056198109197426066013450731128906461455240311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_461de676e4f143f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5284455345788998353129 : Int) * (16022056198109197426066013450731128906461455240311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-84667840526629903185883230835432018657499465269312818283817125933783119 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH3) = N3.frac (-84667840526629903185883230835432018657499465269312818283817125933783119) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-84667840526629903185883230835432018657499465269312818283817125933783119 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135623884785302443861984491403027565625428762733076095683944591869862807157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH3)) = N3.frac (135623884785302443861984491403027565625428762733076095683944591869862807157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135623884785302443861984491403027565625428762733076095683944591869862807157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135623884785302443861984491403027565625428762733076095683944591869862807157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH3)) = q11EdgeS005G003082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F00AtanDown ^ 2) 2 3 q11EdgeS005G003082F00AtanH3 q11EdgeS005G003082F00AtanH2 q11EdgeS005G003082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8b2f82746e0d9810 : q11EdgeS005G003082F00AtanH1 = N3.frac (820204913740639293626137595107718203202126153004237534289182046338450365734838649653743277726949001) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanH1_exact : hsum (-q11EdgeS005G003082F00AtanDown ^ 2) 1 5 = q11EdgeS005G003082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge8 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (-5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F00AtanH1 = N3.frac (820204913740639293626137595107718203202126153004237534289182046338450365734838649653743277726949001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8b2f82746e0d9810
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F00AtanH2 = N3.frac (135623884785302443861984491403027565625428762733076095683944591869862807157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac348846bb6f687c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5284455345788998353129 : Int) * (135623884785302443861984491403027565625428762733076095683944591869862807157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-716698362970362698648587255853120306638362701024594046809657557701409563569320701699041914544253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH2) = N3.frac (-716698362970362698648587255853120306638362701024594046809657557701409563569320701699041914544253) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-716698362970362698648587255853120306638362701024594046809657557701409563569320701699041914544253 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820204913740639293626137595107718203202126153004237534289182046338450365734838649653743277726949001 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH2)) = N3.frac (820204913740639293626137595107718203202126153004237534289182046338450365734838649653743277726949001) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820204913740639293626137595107718203202126153004237534289182046338450365734838649653743277726949001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820204913740639293626137595107718203202126153004237534289182046338450365734838649653743277726949001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH2)) = q11EdgeS005G003082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F00AtanDown ^ 2) 1 4 q11EdgeS005G003082F00AtanH2 q11EdgeS005G003082F00AtanH1 q11EdgeS005G003082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_678da3d65c549186 : q11EdgeS005G003082F00AtanH0 = N3.frac (992721424316440098489165766170531879703991925594487377988218608091228083137675131779750127182946619519124862018397527691717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanH0_exact : hsum (-q11EdgeS005G003082F00AtanDown ^ 2) 0 6 = q11EdgeS005G003082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge8 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (-5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082F00AtanH0 = N3.frac (992721424316440098489165766170531879703991925594487377988218608091228083137675131779750127182946619519124862018397527691717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_678da3d65c549186
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082F00AtanH1 = N3.frac (820204913740639293626137595107718203202126153004237534289182046338450365734838649653743277726949001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8b2f82746e0d9810
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5284455345788998353129 : Int) * (820204913740639293626137595107718203202126153004237534289182046338450365734838649653743277726949001 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1444778747019708528363115050627691912944804644763674451585244176921251338808728152663333829906445583697859191110257258043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH1) = N3.frac (-1444778747019708528363115050627691912944804644763674451585244176921251338808728152663333829906445583697859191110257258043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1444778747019708528363115050627691912944804644763674451585244176921251338808728152663333829906445583697859191110257258043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992721424316440098489165766170531879703991925594487377988218608091228083137675131779750127182946619519124862018397527691717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH1)) = N3.frac (992721424316440098489165766170531879703991925594487377988218608091228083137675131779750127182946619519124862018397527691717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992721424316440098489165766170531879703991925594487377988218608091228083137675131779750127182946619519124862018397527691717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992721424316440098489165766170531879703991925594487377988218608091228083137675131779750127182946619519124862018397527691717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082F00AtanDown ^ 2)) * q11EdgeS005G003082F00AtanH1)) = q11EdgeS005G003082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082F00AtanDown ^ 2) 0 5 q11EdgeS005G003082F00AtanH1 q11EdgeS005G003082F00AtanH0 q11EdgeS005G003082F00AtanH1_exact hBridge33
theorem q11EdgeS005G003082F00AtanP0_exact : (q11EdgeS005G003082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G003082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_228f041ee087179a : q11EdgeS005G003082F00AtanP1 = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanP1_exact : (q11EdgeS005G003082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G003082F00AtanP1 = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_228f041ee087179a
  have hBridge2 : q11EdgeS005G003082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge10 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5284455345788998353129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F00AtanP0 * (q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5284455345788998353129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5284455345788998353129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F00AtanP0 * (q11EdgeS005G003082F00AtanDown ^ 2)) = q11EdgeS005G003082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F00AtanDown ^ 2) 0 q11EdgeS005G003082F00AtanP0 q11EdgeS005G003082F00AtanP1 q11EdgeS005G003082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a032027911312c38 : q11EdgeS005G003082F00AtanP2 = N3.frac (27925468301637922154400001450250274184090641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanP2_exact : (q11EdgeS005G003082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G003082F00AtanP2 = N3.frac (27925468301637922154400001450250274184090641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a032027911312c38
  have hBridge2 : q11EdgeS005G003082F00AtanP1 = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_228f041ee087179a
  have hBridge3 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge10 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5284455345788998353129 : Int) * (5284455345788998353129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (27925468301637922154400001450250274184090641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F00AtanP1 * (q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (27925468301637922154400001450250274184090641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27925468301637922154400001450250274184090641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (27925468301637922154400001450250274184090641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F00AtanP1 * (q11EdgeS005G003082F00AtanDown ^ 2)) = q11EdgeS005G003082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F00AtanDown ^ 2) 1 q11EdgeS005G003082F00AtanP1 q11EdgeS005G003082F00AtanP2 q11EdgeS005G003082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1ef1539537b0da74 : q11EdgeS005G003082F00AtanP3 = N3.frac (147570890250251738483861416124857917805195979753054364921461965689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanP3_exact : (q11EdgeS005G003082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G003082F00AtanP3 = N3.frac (147570890250251738483861416124857917805195979753054364921461965689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ef1539537b0da74
  have hBridge2 : q11EdgeS005G003082F00AtanP2 = N3.frac (27925468301637922154400001450250274184090641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a032027911312c38
  have hBridge3 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge10 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27925468301637922154400001450250274184090641 : Int) * (5284455345788998353129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (147570890250251738483861416124857917805195979753054364921461965689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F00AtanP2 * (q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (147570890250251738483861416124857917805195979753054364921461965689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147570890250251738483861416124857917805195979753054364921461965689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (147570890250251738483861416124857917805195979753054364921461965689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F00AtanP2 * (q11EdgeS005G003082F00AtanDown ^ 2)) = q11EdgeS005G003082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F00AtanDown ^ 2) 2 q11EdgeS005G003082F00AtanP2 q11EdgeS005G003082F00AtanP3 q11EdgeS005G003082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_512a27122c1095d2 : q11EdgeS005G003082F00AtanP4 = N3.frac (779831779865784376403812681021710459778417226165955593049051711830081136060632103790881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanP4_exact : (q11EdgeS005G003082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G003082F00AtanP4 = N3.frac (779831779865784376403812681021710459778417226165955593049051711830081136060632103790881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_512a27122c1095d2
  have hBridge2 : q11EdgeS005G003082F00AtanP3 = N3.frac (147570890250251738483861416124857917805195979753054364921461965689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ef1539537b0da74
  have hBridge3 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge10 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147570890250251738483861416124857917805195979753054364921461965689 : Int) * (5284455345788998353129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (779831779865784376403812681021710459778417226165955593049051711830081136060632103790881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F00AtanP3 * (q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (779831779865784376403812681021710459778417226165955593049051711830081136060632103790881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (779831779865784376403812681021710459778417226165955593049051711830081136060632103790881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (779831779865784376403812681021710459778417226165955593049051711830081136060632103790881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F00AtanP3 * (q11EdgeS005G003082F00AtanDown ^ 2)) = q11EdgeS005G003082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F00AtanDown ^ 2) 3 q11EdgeS005G003082F00AtanP3 q11EdgeS005G003082F00AtanP4 q11EdgeS005G003082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_41f15bba4d6acd58 : q11EdgeS005G003082F00AtanP5 = N3.frac (4120986217927893620536380534242384353021200172312602476423889455524120311588371867990603967290696706808016649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanP5_exact : (q11EdgeS005G003082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G003082F00AtanP5 = N3.frac (4120986217927893620536380534242384353021200172312602476423889455524120311588371867990603967290696706808016649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41f15bba4d6acd58
  have hBridge2 : q11EdgeS005G003082F00AtanP4 = N3.frac (779831779865784376403812681021710459778417226165955593049051711830081136060632103790881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_512a27122c1095d2
  have hBridge3 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge10 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (779831779865784376403812681021710459778417226165955593049051711830081136060632103790881 : Int) * (5284455345788998353129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4120986217927893620536380534242384353021200172312602476423889455524120311588371867990603967290696706808016649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F00AtanP4 * (q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (4120986217927893620536380534242384353021200172312602476423889455524120311588371867990603967290696706808016649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4120986217927893620536380534242384353021200172312602476423889455524120311588371867990603967290696706808016649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4120986217927893620536380534242384353021200172312602476423889455524120311588371867990603967290696706808016649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F00AtanP4 * (q11EdgeS005G003082F00AtanDown ^ 2)) = q11EdgeS005G003082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F00AtanDown ^ 2) 4 q11EdgeS005G003082F00AtanP4 q11EdgeS005G003082F00AtanP5 q11EdgeS005G003082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_17b194465292a68e : q11EdgeS005G003082F00AtanP6 = N3.frac (21777167649251843606847292242606233015014942595136218258976153496204073186717516575030265282718547301703934955331587803435813244721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanP6_exact : (q11EdgeS005G003082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G003082F00AtanP6 = N3.frac (21777167649251843606847292242606233015014942595136218258976153496204073186717516575030265282718547301703934955331587803435813244721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_17b194465292a68e
  have hBridge2 : q11EdgeS005G003082F00AtanP5 = N3.frac (4120986217927893620536380534242384353021200172312602476423889455524120311588371867990603967290696706808016649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41f15bba4d6acd58
  have hBridge3 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72694259373 : Int) * (72694259373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5284455345788998353129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082F00AtanDown ^ 2) = (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanDown) := pow_two q11EdgeS005G003082F00AtanDown
  have hBridge10 : (q11EdgeS005G003082F00AtanDown ^ 2) = N3.frac (5284455345788998353129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4120986217927893620536380534242384353021200172312602476423889455524120311588371867990603967290696706808016649 : Int) * (5284455345788998353129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (21777167649251843606847292242606233015014942595136218258976153496204073186717516575030265282718547301703934955331587803435813244721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082F00AtanP5 * (q11EdgeS005G003082F00AtanDown ^ 2)) = N3.frac (21777167649251843606847292242606233015014942595136218258976153496204073186717516575030265282718547301703934955331587803435813244721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21777167649251843606847292242606233015014942595136218258976153496204073186717516575030265282718547301703934955331587803435813244721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (21777167649251843606847292242606233015014942595136218258976153496204073186717516575030265282718547301703934955331587803435813244721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082F00AtanP5 * (q11EdgeS005G003082F00AtanDown ^ 2)) = q11EdgeS005G003082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082F00AtanDown ^ 2) 5 q11EdgeS005G003082F00AtanP5 q11EdgeS005G003082F00AtanP6 q11EdgeS005G003082F00AtanP5_exact hBridge19
def q11EdgeS005G003082F00AtanSeries : QI := ⟨((1134150050085912610112150001000117501191258740264015871762356702560533940556837888431092507470351801651326750090236331179339040068079781765069676468375111176803 : Rat) / (5005 * 2 ^ 520)), ((1134150050101538180574288140212202982359827374420512716444866053954827377090023383672029158623766392208233763349115388002653703364293511105832912417897798856093 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G003082F00AtanShifted : QI := ⟨((867769691574488777269080524527524810121893935067288295544754470663840736974919253696522884290800171324432205675870947633783197339620617200490134961932547615842536935767525107 : Rat) / (477313995361328125 * 2 ^ 520)), ((173553938315195789558722516941572206210404613294169749242784323721713575448271264146583562319774017892727317118596170324469830449130462516865016389902607137083587772472232809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G003082F00AtanPositive : QI := ⟨((341143238983926364440676785899881092832471671459873063154721950204344583533610994800274347629112367695865501236911676217979707672196917381070622987399947177216077110464345239 : Rat) / (95462799072265625 * 2 ^ 520)), ((1705716194921121992736107649676001780122195495919236833321199045686672827570173977686427240279134454692127269507713860231734587194045501366888628109086302151771742119207778573 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G003082F00AtanValue : QI := ⟨((1144734272941 : Rat) / 1099511627776), ((1144734272943 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c747ce399e6e8c36 : q11EdgeS005G003082F00AtanSeries.lo = N3.frac (1134150050085912610112150001000117501191258740264015871762356702560533940556837888431092507470351801651326750090236331179339040068079781765069676468375111176803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bb47ed2e6290638 : q11EdgeS005G003082F00AtanSeries.hi = N3.frac (1134150050101538180574288140212202982359827374420512716444866053954827377090023383672029158623766392208233763349115388002653703364293511105832912417897798856093) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanSeries_exact : atser q11EdgeS005G003082F00AtanRatio = q11EdgeS005G003082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082F00AtanRatio q11EdgeS005G003082F00AtanDown q11EdgeS005G003082F00AtanUp q11EdgeS005G003082F00AtanH0 q11EdgeS005G003082F00AtanP6 q11EdgeS005G003082F00AtanSeries
    q11EdgeS005G003082F00AtanDown_exact q11EdgeS005G003082F00AtanUp_exact q11EdgeS005G003082F00AtanH0_exact q11EdgeS005G003082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F00AtanDown = N3.frac (72694259373) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082F00AtanUp = N3.frac (36347129687) (549755813888) := by simp only [q11EdgeS005G003082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082F00AtanH0 = N3.frac (992721424316440098489165766170531879703991925594487377988218608091228083137675131779750127182946619519124862018397527691717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_678da3d65c549186
  have hBridge7 : q11EdgeS005G003082F00AtanP6 = N3.frac (21777167649251843606847292242606233015014942595136218258976153496204073186717516575030265282718547301703934955331587803435813244721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_17b194465292a68e
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (72694259373 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G003082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (72694259373 : Int) * (992721424316440098489165766170531879703991925594487377988218608091228083137675131779750127182946619519124862018397527691717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (72165148704393285747589081636392913412567223502663382674450254434808770721711763697809110854566859381736807253538226175843625581713441 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanH0) = N3.frac (72165148704393285747589081636392913412567223502663382674450254434808770721711763697809110854566859381736807253538226175843625581713441) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (72694259373 : Int) * (21777167649251843606847292242606233015014942595136218258976153496204073186717516575030265282718547301703934955331587803435813244721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1583075073504018208554588901086748344299972040481537978384350987674919667174317808387676719786939252107835132497595613002886348568937097019933 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanP6) = N3.frac (1583075073504018208554588901086748344299972040481537978384350987674919667174317808387676719786939252107835132497595613002886348568937097019933) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1583075073504018208554588901086748344299972040481537978384350987674919667174317808387676719786939252107835132497595613002886348568937097019933 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1583075073504018208554588901086748344299972040481537978384350987674919667174317808387676719786939252107835132497595613002886348568937097019933 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanP6) / (13 : Rat)) = N3.frac (1583075073504018208554588901086748344299972040481537978384350987674919667174317808387676719786939252107835132497595613002886348568937097019933) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((72165148704393285747589081636392913412567223502663382674450254434808770721711763697809110854566859381736807253538226175843625581713441 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1583075073504018208554588901086748344299972040481537978384350987674919667174317808387676719786939252107835132497595613002886348568937097019933 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1134150050085912610112150001000117501191258740264015871762356702560533940556837888431092507470351801651326750090236331179339040068079781765069676468375111176803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanH0) - ((q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanP6) / (13 : Rat))) = N3.frac (1134150050085912610112150001000117501191258740264015871762356702560533940556837888431092507470351801651326750090236331179339040068079781765069676468375111176803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((72165148704393285747589081636392913412567223502663382674450254434808770721711763697809110854566859381736807253538226175843625581713441 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1583075073504018208554588901086748344299972040481537978384350987674919667174317808387676719786939252107835132497595613002886348568937097019933 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1134150050085913829079956599094138088224712577060240982740827873344777296507098398119236231695064260162400986033460454212391063216701793987558074549939816525213 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanH0) + ((q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanP6) / (13 : Rat))) = N3.frac (1134150050085913829079956599094138088224712577060240982740827873344777296507098398119236231695064260162400986033460454212391063216701793987558074549939816525213) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((36347129687 : Int) * 1099511627776 - (72694259373 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G003082F00AtanUp - q11EdgeS005G003082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1134150050085913829079956599094138088224712577060240982740827873344777296507098398119236231695064260162400986033460454212391063216701793987558074549939816525213 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1134150050101538180574288140212202982359827374420512716444866053954827377090023383672029158623766392208233763349115388002653703364293511105832912417897798856093 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanH0) + ((q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G003082F00AtanUp - q11EdgeS005G003082F00AtanDown)) = N3.frac (1134150050101538180574288140212202982359827374420512716444866053954827377090023383672029158623766392208233763349115388002653703364293511105832912417897798856093) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G003082F00AtanSeries.lo = N3.frac (1134150050085912610112150001000117501191258740264015871762356702560533940556837888431092507470351801651326750090236331179339040068079781765069676468375111176803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c747ce399e6e8c36
  have hBridge52 : q11EdgeS005G003082F00AtanSeries.hi = N3.frac (1134150050101538180574288140212202982359827374420512716444866053954827377090023383672029158623766392208233763349115388002653703364293511105832912417897798856093) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bb47ed2e6290638
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1134150050085912610112150001000117501191258740264015871762356702560533940556837888431092507470351801651326750090236331179339040068079781765069676468375111176803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1134150050085912610112150001000117501191258740264015871762356702560533940556837888431092507470351801651326750090236331179339040068079781765069676468375111176803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanH0) - ((q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanP6) / (13 : Rat))) = q11EdgeS005G003082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1134150050101538180574288140212202982359827374420512716444866053954827377090023383672029158623766392208233763349115388002653703364293511105832912417897798856093 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1134150050101538180574288140212202982359827374420512716444866053954827377090023383672029158623766392208233763349115388002653703364293511105832912417897798856093 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanH0) + ((q11EdgeS005G003082F00AtanDown * q11EdgeS005G003082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G003082F00AtanUp - q11EdgeS005G003082F00AtanDown)) = q11EdgeS005G003082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1128e1331b936f9f : q11EdgeS005G003082F00AtanShifted.lo = N3.frac (867769691574488777269080524527524810121893935067288295544754470663840736974919253696522884290800171324432205675870947633783197339620617200490134961932547615842536935767525107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd0eacc573cf3022 : q11EdgeS005G003082F00AtanShifted.hi = N3.frac (173553938315195789558722516941572206210404613294169749242784323721713575448271264146583562319774017892727317118596170324469830449130462516865016389902607137083587772472232809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanShifted_exact : atanS q11EdgeS005G003082F00AtanReduced = q11EdgeS005G003082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082F00AtanReduced q11EdgeS005G003082F00AtanRatio q11EdgeS005G003082F00AtanIndex q11EdgeS005G003082F00AtanSeries q11EdgeS005G003082F00AtanShifted
    q11EdgeS005G003082F00AtanIndex_exact q11EdgeS005G003082F00AtanRatio_exact q11EdgeS005G003082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082F00AtanSeries.lo = N3.frac (1134150050085912610112150001000117501191258740264015871762356702560533940556837888431092507470351801651326750090236331179339040068079781765069676468375111176803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c747ce399e6e8c36
  have hBridge9 : q11EdgeS005G003082F00AtanSeries.hi = N3.frac (1134150050101538180574288140212202982359827374420512716444866053954827377090023383672029158623766392208233763349115388002653703364293511105832912417897798856093) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bb47ed2e6290638
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1134150050085912610112150001000117501191258740264015871762356702560533940556837888431092507470351801651326750090236331179339040068079781765069676468375111176803 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (867769691574488777269080524527524810121893935067288295544754470663840736974919253696522884290800171324432205675870947633783197339620617200490134961932547615842536935767525107 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G003082F00AtanSeries.lo) = N3.frac (867769691574488777269080524527524810121893935067288295544754470663840736974919253696522884290800171324432205675870947633783197339620617200490134961932547615842536935767525107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1134150050101538180574288140212202982359827374420512716444866053954827377090023383672029158623766392208233763349115388002653703364293511105832912417897798856093 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (173553938315195789558722516941572206210404613294169749242784323721713575448271264146583562319774017892727317118596170324469830449130462516865016389902607137083587772472232809 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G003082F00AtanSeries.hi) = N3.frac (173553938315195789558722516941572206210404613294169749242784323721713575448271264146583562319774017892727317118596170324469830449130462516865016389902607137083587772472232809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082F00AtanShifted.lo = N3.frac (867769691574488777269080524527524810121893935067288295544754470663840736974919253696522884290800171324432205675870947633783197339620617200490134961932547615842536935767525107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1128e1331b936f9f
  have hBridge21 : q11EdgeS005G003082F00AtanShifted.hi = N3.frac (173553938315195789558722516941572206210404613294169749242784323721713575448271264146583562319774017892727317118596170324469830449130462516865016389902607137083587772472232809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd0eacc573cf3022
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (867769691574488777269080524527524810121893935067288295544754470663840736974919253696522884290800171324432205675870947633783197339620617200490134961932547615842536935767525107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (867769691574488777269080524527524810121893935067288295544754470663840736974919253696522884290800171324432205675870947633783197339620617200490134961932547615842536935767525107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G003082F00AtanSeries.lo) = q11EdgeS005G003082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (173553938315195789558722516941572206210404613294169749242784323721713575448271264146583562319774017892727317118596170324469830449130462516865016389902607137083587772472232809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (173553938315195789558722516941572206210404613294169749242784323721713575448271264146583562319774017892727317118596170324469830449130462516865016389902607137083587772472232809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G003082F00AtanSeries.hi) = q11EdgeS005G003082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4e8a7e7de559ccdc : q11EdgeS005G003082F00AtanPositive.lo = N3.frac (341143238983926364440676785899881092832471671459873063154721950204344583533610994800274347629112367695865501236911676217979707672196917381070622987399947177216077110464345239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_740547d8bac22e4b : q11EdgeS005G003082F00AtanPositive.hi = N3.frac (1705716194921121992736107649676001780122195495919236833321199045686672827570173977686427240279134454692127269507713860231734587194045501366888628109086302151771742119207778573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082F00AtanPositive_exact : atanP q11EdgeS005G003082F00AtanMagnitude = q11EdgeS005G003082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082F00AtanMagnitude q11EdgeS005G003082F00AtanReduced q11EdgeS005G003082F00AtanShifted q11EdgeS005G003082F00AtanPositive
    q11EdgeS005G003082F00AtanReduced_exact q11EdgeS005G003082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F00AtanMagnitude = N3.frac (15652326913198535290149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9163955391050000000000 < (15652326913198535290149 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G003082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G003082F00AtanShifted.lo = N3.frac (867769691574488777269080524527524810121893935067288295544754470663840736974919253696522884290800171324432205675870947633783197339620617200490134961932547615842536935767525107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1128e1331b936f9f
  have hBridge24 : q11EdgeS005G003082F00AtanShifted.hi = N3.frac (173553938315195789558722516941572206210404613294169749242784323721713575448271264146583562319774017892727317118596170324469830449130462516865016389902607137083587772472232809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd0eacc573cf3022
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (173553938315195789558722516941572206210404613294169749242784323721713575448271264146583562319774017892727317118596170324469830449130462516865016389902607137083587772472232809 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (341143238983926364440676785899881092832471671459873063154721950204344583533610994800274347629112367695865501236911676217979707672196917381070622987399947177216077110464345239 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082F00AtanShifted.hi) = N3.frac (341143238983926364440676785899881092832471671459873063154721950204344583533610994800274347629112367695865501236911676217979707672196917381070622987399947177216077110464345239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (867769691574488777269080524527524810121893935067288295544754470663840736974919253696522884290800171324432205675870947633783197339620617200490134961932547615842536935767525107 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1705716194921121992736107649676001780122195495919236833321199045686672827570173977686427240279134454692127269507713860231734587194045501366888628109086302151771742119207778573 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082F00AtanShifted.lo) = N3.frac (1705716194921121992736107649676001780122195495919236833321199045686672827570173977686427240279134454692127269507713860231734587194045501366888628109086302151771742119207778573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G003082F00AtanPositive.lo = N3.frac (341143238983926364440676785899881092832471671459873063154721950204344583533610994800274347629112367695865501236911676217979707672196917381070622987399947177216077110464345239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e8a7e7de559ccdc
  have hBridge46 : q11EdgeS005G003082F00AtanPositive.hi = N3.frac (1705716194921121992736107649676001780122195495919236833321199045686672827570173977686427240279134454692127269507713860231734587194045501366888628109086302151771742119207778573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_740547d8bac22e4b
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (341143238983926364440676785899881092832471671459873063154721950204344583533610994800274347629112367695865501236911676217979707672196917381070622987399947177216077110464345239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (341143238983926364440676785899881092832471671459873063154721950204344583533610994800274347629112367695865501236911676217979707672196917381070622987399947177216077110464345239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082F00AtanShifted.hi) = q11EdgeS005G003082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1705716194921121992736107649676001780122195495919236833321199045686672827570173977686427240279134454692127269507713860231734587194045501366888628109086302151771742119207778573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1705716194921121992736107649676001780122195495919236833321199045686672827570173977686427240279134454692127269507713860231734587194045501366888628109086302151771742119207778573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082F00AtanShifted.lo) = q11EdgeS005G003082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G003082F00AtanValue_exact : atanI q11EdgeS005G003082F00AtanArgument = q11EdgeS005G003082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082F00AtanArgument q11EdgeS005G003082F00AtanMagnitude q11EdgeS005G003082F00AtanPositive q11EdgeS005G003082F00AtanValue
    q11EdgeS005G003082F00AtanMagnitude_exact q11EdgeS005G003082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F00AtanArgument = N3.frac (15652326913198535290149) (9163955391050000000000) := by simp only [q11EdgeS005G003082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9163955391050000000000 ≤ (15652326913198535290149 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082F00AtanPositive.lo = N3.frac (341143238983926364440676785899881092832471671459873063154721950204344583533610994800274347629112367695865501236911676217979707672196917381070622987399947177216077110464345239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e8a7e7de559ccdc
  have hBridge10 : q11EdgeS005G003082F00AtanPositive.hi = N3.frac (1705716194921121992736107649676001780122195495919236833321199045686672827570173977686427240279134454692127269507713860231734587194045501366888628109086302151771742119207778573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_740547d8bac22e4b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1144734272941 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (341143238983926364440676785899881092832471671459873063154721950204344583533610994800274347629112367695865501236911676217979707672196917381070622987399947177216077110464345239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46870747315799200280886978572591274386916317355853200604717493731069935578218647713119451741891363895994174588967087809233126626741759079676543694196202203786796942925758464 rfl
  have hInt13 : (341143238983926364440676785899881092832471671459873063154721950204344583533610994800274347629112367695865501236911676217979707672196917381070622987399947177216077110464345239 : Int) * 1099511627776 < ((1144734272941 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 280795652534604600907433310079851400749969551453057584822559972215353057441889275230695884499931642234809582492201675298789520753501368764961641917500335396213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS005G003082F00AtanPositive.lo) = N3.frac (1144734272941) 1099511627776 := root129_rdn_cert (1144734272941 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1144734272943 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1705716194921121992736107649676001780122195495919236833321199045686672827570173977686427240279134454692127269507713860231734587194045501366888628109086302151771742119207778573 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 234481565425863641718582989846083120043238601463964997657988108906641286209271219635988807934737966616176071512361257261083740398503784447581471585291483889444454360204443647 rfl
  have hInt17 : (1705716194921121992736107649676001780122195495919236833321199045686672827570173977686427240279134454692127269507713860231734587194045501366888628109086302151771742119207778573 : Int) * 1099511627776 ≤ (1144734272943 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1403850433826155364223018453416130255641190742580588929478399220825473678891268395083087873274377064037842713893482558279029496502711854775609456473191204110555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS005G003082F00AtanPositive.hi) = N3.frac (1144734272943) 1099511627776 := root129_rup_cert (1144734272943 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082F00AtanValue.lo = N3.frac (1144734272941) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082F00AtanValue.hi = N3.frac (1144734272943) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1144734272941 : Int) * 1099511627776 = (1144734272941 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082F00AtanPositive.lo) = q11EdgeS005G003082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1144734272943 : Int) * 1099511627776 = (1144734272943 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082F00AtanPositive.hi) = q11EdgeS005G003082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082F00 : EV := ⟨⟨((422829639311 : Rat) / 549755813888), ((211414819657 : Rat) / 274877906944)⟩, ⟨((218120368831 : Rat) / 274877906944), ((1744962950651 : Rat) / 2199023255552)⟩, ⟨((1144734272941 : Rat) / 1099511627776), ((1144734272943 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G003082F00AtU_exact : edge q11EdgeS005G003082F00U q11EdgeS005G003082Y = q11EdgeS005G003082F00 := by
  refine q11Edge082_exact q11EdgeS005G003082F00U q11EdgeS005G003082Y q11EdgeS005G003082F00LogArgument q11EdgeS005G003082F00AtanArgument q11EdgeS005G003082F00LogValue q11EdgeS005G003082F00AtanValue q11EdgeS005G003082F00
    q11EdgeS005G003082F00LogArgument_exact q11EdgeS005G003082F00AtanArgument_exact q11EdgeS005G003082F00LogValue_exact q11EdgeS005G003082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082F00U = N3.frac (15652326913198535290149) (8202764188675058005000) := by simp only [q11EdgeS005G003082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 8202764188675058005000 ≤ (15652326913198535290149 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082F00LogValue.lo = N3.frac (218120368831) (137438953472) := by simp only [q11EdgeS005G003082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082F00LogValue.hi = N3.frac (1744962950651) (1099511627776) := by simp only [q11EdgeS005G003082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (218120368831 : Int) * (274877906944 : Int) = (218120368831 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.lo) = N3.frac (218120368831) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1744962950651 : Int) * (2199023255552 : Int) = (1744962950651 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.hi) = N3.frac (1744962950651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082F00AtanValue.lo = N3.frac (1144734272941) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082F00AtanValue.hi = N3.frac (1144734272943) (1099511627776) := by simp only [q11EdgeS005G003082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((218120368831 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-56757538113 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.lo) - (1 : Rat)) = N3.frac (-56757538113) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (15652326913198535290149 : Int) * (-56757538113 : Int) * (2254758651338198252952192286720000 : Int) = (-888387541333001509466407380948837 : Int) * 8202764188675058005000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.lo) - (1 : Rat))) = N3.frac (-888387541333001509466407380948837) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (1144734272941 : Int) * (14092241570863739080951201792 : Int) = (16391084080995904825903203125 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082F00AtanValue.lo) = N3.frac (16391084080995904825903203125) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-888387541333001509466407380948837 : Int) * 14092241570863739080951201792 + (16391084080995904825903203125 : Int) * 2254758651338198252952192286720000) * (2254758651338198252952192286720000 : Int) = (1734185911626343262678105119051163 : Int) * 2254758651338198252952192286720000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F00AtanValue.lo)) = N3.frac (1734185911626343262678105119051163) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1744962950651 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-454060304901 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.hi) - (1 : Rat)) = N3.frac (-454060304901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (15652326913198535290149 : Int) * (-454060304901 : Int) * (18038069210705586023617538293760000 : Int) = (-7107100330617055094991663441720249 : Int) * 8202764188675058005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.hi) - (1 : Rat))) = N3.frac (-7107100330617055094991663441720249) (18038069210705586023617538293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (1144734272943 : Int) * (14092241570863739080951201792 : Int) = (16391084081024542186500234375 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082F00AtanValue.hi) = N3.frac (16391084081024542186500234375) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-7107100330617055094991663441720249 : Int) * 14092241570863739080951201792 + (16391084081024542186500234375 : Int) * 18038069210705586023617538293760000) * (18038069210705586023617538293760000 : Int) = (13873487293094358903728636558279751 : Int) * 18038069210705586023617538293760000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F00AtanValue.hi)) = N3.frac (13873487293094358903728636558279751) (18038069210705586023617538293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2254758651338198252952192286720000 : Nat) := by decide +kernel
  have hInt79 : (845659278622 : Int) * 2254758651338198252952192286720000 ≤ (1734185911626343262678105119051163 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1734185911626343262678105119051163 : Int) * 1099511627776 < ((845659278622 : Int)+1) * 2254758651338198252952192286720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F00AtanValue.lo))) = N3.frac (845659278622) 1099511627776 := root129_rdn_cert (845659278622 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (18038069210705586023617538293760000 : Nat) := by decide +kernel
  have hInt83 : ((845659278628 : Int)-1) * 18038069210705586023617538293760000 < (13873487293094358903728636558279751 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (13873487293094358903728636558279751 : Int) * 1099511627776 ≤ (845659278628 : Int) * 18038069210705586023617538293760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F00AtanValue.hi))) = N3.frac (845659278628) 1099511627776 := root129_rup_cert (845659278628 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082F00.g.lo = N3.frac (422829639311) (549755813888) := by simp only [q11EdgeS005G003082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (845659278622 : Int) * 549755813888 = (422829639311 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F00AtanValue.lo))) = q11EdgeS005G003082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082F00.g.hi = N3.frac (211414819657) (274877906944) := by simp only [q11EdgeS005G003082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (845659278628 : Int) * 274877906944 = (211414819657 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082F00AtanValue.hi))) = q11EdgeS005G003082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082F00.l.lo = N3.frac (218120368831) (274877906944) := by simp only [q11EdgeS005G003082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (218120368831 : Int) * 274877906944 = (218120368831 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.lo) = q11EdgeS005G003082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082F00.l.hi = N3.frac (1744962950651) (2199023255552) := by simp only [q11EdgeS005G003082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1744962950651 : Int) * 2199023255552 = (1744962950651 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082F00LogValue.hi) = q11EdgeS005G003082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082F00.a.lo = N3.frac (1144734272941) (1099511627776) := by simp only [q11EdgeS005G003082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1144734272941 : Int) * 1099511627776 = (1144734272941 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082F00AtanValue.lo = q11EdgeS005G003082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082F00.a.hi = N3.frac (1144734272943) (1099511627776) := by simp only [q11EdgeS005G003082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1144734272943 : Int) * 1099511627776 = (1144734272943 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082F00AtanValue.hi = q11EdgeS005G003082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082F00_exact : edge (q11EdgeS005G003082X + frequencyEdge 0) q11EdgeS005G003082Y = q11EdgeS005G003082F00 := by
  rw [q11EdgeS005G003082F00U_exact]
  exact q11EdgeS005G003082F00AtU_exact

end Li2Lean.P0.Q11Data
end
